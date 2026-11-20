import «lj_F»

/-!
Result driver for `lj_F`: `plato_lj_f <input>`. The input holds `n`, then σ (n×n), ε (n×n) and
positions (3n), as little-endian f64, as for the Rust driver `lj_f`. Checks that the atoms are
distinct, prints the bits, in hex, of each value of `lj_F_compiled` on it, then the path of its
compiled shared library on stderr. Timing is done by the Rust driver, which loads that library and
calls the native code.
-/

open Plato

/-- 16 hex digits. -/
def hex16 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: plato_lj_f <input>")
  let bytes ← IO.FS.readBinFile path
  let n := (Float.ofBits (bytes.extract 0 8).toUInt64LE!).toUInt64.toNat
  let part (off len : Nat) := bytes.extract (8 + 8 * off) (8 + 8 * (off + len))
  let some σ := PackedArray.ofBytes? (n * n) (part 0 (n * n)) | throw (IO.userError "bad σ")
  let some ε := PackedArray.ofBytes? (n * n) (part (n * n) (n * n)) | throw (IO.userError "bad ε")
  let some pos := PackedArray.ofBytes? (3 * n) (part (2 * n * n) (3 * n)) | throw (IO.userError "bad positions")
  if h : 16 * (n * n) + 24 * n < 2 ^ 64 then
    if hd : _ then
      let out := lj_F_compiled n h σ ε pos hd
      for k in [0:3 * n] do
        IO.println (hex16 (F64.toUInt64 (out.get k)))
    else throw (IO.userError "two atoms at the same position")
  else throw (IO.userError "n too large")
  IO.eprintln (← Plato.Runtime.libPath lj_F_compiled.key)
