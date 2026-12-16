module

@[expose] public section

namespace Togepi

def base64 (bytes : ByteArray) : String :=
  let table := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let char (n : Nat) := table[n % 64]!
  let data := bytes.data
  (List.range ((bytes.size + 2) / 3)).foldl (init := "") fun out k =>
    let byte (i : Nat) : Option Nat := data[3 * k + i]?.map (·.toNat)
    let n := (byte 0).getD 0 * 65536 + (byte 1).getD 0 * 256 + (byte 2).getD 0
    out.push (char (n / 262144)) |>.push (char (n / 4096))
      |>.push (if (byte 1).isSome then char (n / 64) else '=')
      |>.push (if (byte 2).isSome then char n else '=')

def base64Decode (text : String) : Option ByteArray := do
  let table := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
  let digits ← (text.toList.filter (fun c => c != '=' && !c.isWhitespace)).mapM table.idxOf?
  let bits := digits.foldl (init := (0, 0, ByteArray.empty)) fun (buffer, count, out) digit =>
    let buffer := buffer * 64 + digit
    if count + 6 ≥ 8 then
      let count := count + 6 - 8
      (buffer % 2 ^ count, count, out.push (buffer / 2 ^ count).toUInt8)
    else (buffer, count + 6, out)
  return bits.2.2

end Togepi
