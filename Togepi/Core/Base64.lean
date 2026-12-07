module

@[expose] public section

namespace Togepi

def base64 (bytes : ByteArray) : String :=
  let table := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let char (n : Nat) := table[n % 64]!
  (List.range ((bytes.size + 2) / 3)).foldl (init := "") fun out k =>
    let byte (i : Nat) : Option Nat := bytes.data[3 * k + i]?.map (·.toNat)
    let n := (byte 0).getD 0 * 65536 + (byte 1).getD 0 * 256 + (byte 2).getD 0
    out.push (char (n / 262144)) |>.push (char (n / 4096))
      |>.push (if (byte 1).isSome then char (n / 64) else '=')
      |>.push (if (byte 2).isSome then char n else '=')

end Togepi
