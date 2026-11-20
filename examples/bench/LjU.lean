import «lj_U»

/-!
Result driver for `lj_U`: `plato_lj_u <input>`. The input holds `n`, then σ (n×n), ε (n×n) and
positions (3n), as little-endian f64, as for the Rust driver `lj_u`. Prints the bits, in hex, of
`lj_U_compiled` on it, then the path of its compiled shared library on stderr. Timing is done by
the Rust driver, which loads that library and calls the native code.
-/

open Plato

/-- 16 hex digits. -/
def hex16 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: plato_lj_u <input>")
  let bytes ← IO.FS.readBinFile path
  let n := (Float.ofBits (bytes.extract 0 8).toUInt64LE!).toUInt64.toNat
  let part (off len : Nat) := bytes.extract (8 + 8 * off) (8 + 8 * (off + len))
  let some σ := PackedArray.ofBytes? (n * n) (part 0 (n * n)) | throw (IO.userError "bad σ")
  let some ε := PackedArray.ofBytes? (n * n) (part (n * n) (n * n)) | throw (IO.userError "bad ε")
  let some pos := PackedArray.ofBytes? (3 * n) (part (2 * n * n) (3 * n)) | throw (IO.userError "bad positions")
  if h : 16 * (n * n) + 24 * n < 2 ^ 64 then
    IO.println (hex16 (F64.toUInt64 (lj_U_compiled n h σ ε pos)))
  else throw (IO.userError "n too large")
  IO.eprintln (← Plato.Runtime.libPath lj_U_compiled.key)
