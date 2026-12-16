module

public import Togepi.Core.Object

@[expose] public section

namespace Togepi.Helm

def piFraction (bits : Nat) : Nat :=
  let one := 2 ^ (bits + 64)
  let rec arctangent (square : Nat) (power index : Nat) (sum : Int) : Nat → Int
    | 0 => sum
    | fuel + 1 =>
      if power == 0 then sum else
      let term : Int := power / (2 * index + 1)
      arctangent square (power / square) (index + 1) (if index % 2 == 0 then sum + term else sum - term) fuel
  let pi := 16 * arctangent 25 (one / 5) 0 0 bits - 4 * arctangent (239 * 239) (one / 239) 0 0 bits
  (pi.toNat / 2 ^ 64) % 2 ^ bits

structure Blowfish where
  keys : Array UInt32
  boxes : Array UInt32

namespace Blowfish

def initial (_ : Unit) : Blowfish :=
  let count := 18 + 1024
  let digits := piFraction (32 * count)
  let word (index : Nat) : UInt32 := (digits >>> (32 * (count - 1 - index))).toUInt32
  ⟨(Array.range 18).map word, (Array.range 1024).map fun index => word (index + 18)⟩

def encrypt (cipher : Blowfish) (left right : UInt32) : UInt32 × UInt32 := Id.run do
  let mut left := left
  let mut right := right
  for round in [0:16] do
    left := left ^^^ cipher.keys[round]!
    let mixed := ((cipher.boxes[(left >>> 24).toNat]! + cipher.boxes[256 + ((left >>> 16) &&& 0xff).toNat]!)
      ^^^ cipher.boxes[512 + ((left >>> 8) &&& 0xff).toNat]!) + cipher.boxes[768 + (left &&& 0xff).toNat]!
    (left, right) := (right ^^^ mixed, left)
  return (right ^^^ cipher.keys[17]!, left ^^^ cipher.keys[16]!)

def words (bytes : ByteArray) (count : Nat) : Array UInt32 :=
  (Array.range count).map fun index => (List.range 4).foldl (init := 0) fun word offset =>
    (word <<< 8) ||| (bytes.get! ((index * 4 + offset) % bytes.size)).toUInt32

def expand (cipher : Blowfish) (key salt : Array UInt32) : Blowfish := Id.run do
  let mut keys := cipher.keys.zipWith (· ^^^ ·) key
  let mut boxes := cipher.boxes
  let mut left := 0
  let mut right := 0
  for index in [0:9] do
    (left, right) := encrypt ⟨keys, boxes⟩ (left ^^^ salt[(index * 2) % 4]!) (right ^^^ salt[(index * 2 + 1) % 4]!)
    keys := (keys.set! (index * 2) left).set! (index * 2 + 1) right
  for index in [0:512] do
    (left, right) := encrypt ⟨keys, boxes⟩ (left ^^^ salt[(index * 2 + 2) % 4]!) (right ^^^ salt[(index * 2 + 3) % 4]!)
    boxes := (boxes.set! (index * 2) left).set! (index * 2 + 1) right
  return ⟨keys, boxes⟩

end Blowfish

def bcryptBase64 (bytes : List UInt8) : String :=
  let alphabet := "./ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".toList.toArray
  let digit (value : Nat) := alphabet[value % 64]!
  String.ofList (go digit bytes)
where
  go (digit : Nat → Char) : List UInt8 → List Char
    | a :: b :: c :: rest =>
      let value := a.toNat * 65536 + b.toNat * 256 + c.toNat
      digit (value / 262144) :: digit (value / 4096) :: digit (value / 64) :: digit value :: go digit rest
    | [a, b] =>
      let value := a.toNat * 65536 + b.toNat * 256
      [digit (value / 262144), digit (value / 4096), digit (value / 64)]
    | [a] => [digit (a.toNat / 4), digit (a.toNat * 16)]
    | [] => []

def bcrypt (password : String) (salt : ByteArray) (cost : Nat := 10) : String := Id.run do
  let key := Blowfish.words (password.toUTF8.push 0 |>.extract 0 72) 18
  let salted := Blowfish.words salt 18
  let zero : Array UInt32 := #[0, 0, 0, 0]
  let mut cipher := (Blowfish.initial ()).expand key (Blowfish.words salt 4)
  for _ in [0:2 ^ cost] do cipher := (cipher.expand key zero).expand salted zero
  let text := Blowfish.words "OrpheanBeholderScryDoubt".toUTF8 6
  let mut hash := []
  for block in [0:3] do
    let mut pair := (text[block * 2]!, text[block * 2 + 1]!)
    for _ in [0:64] do pair := cipher.encrypt pair.1 pair.2
    for word in [pair.1, pair.2] do
      hash := hash ++ ([24, 16, 8, 0] : List UInt32).map fun shift => (word >>> shift).toUInt8
  let padded := if cost < 10 then s!"0{cost}" else toString cost
  return s!"$2a${padded}${bcryptBase64 salt.data.toList}{bcryptBase64 (hash.take 23)}"

end Togepi.Helm
