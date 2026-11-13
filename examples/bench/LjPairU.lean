import «lj_pair_U»

/-!
Result driver for `lj_pair_U`: `plato_lj_pair_u <input>`. The input holds records of 8
little-endian f64 (σ ε x1 y1 z1 x2 y2 z2), as for the Rust driver `lj_pair_u`. Prints the bits,
in hex, of `lj_pair_U_compiled` on each record, then the path of its compiled shared library on
stderr. Timing is done by the Rust driver, which loads that library and calls the native code with
the same loop as the baseline.
-/

open Plato

/-- The little-endian `UInt64` at byte offset `off`. -/
def readU64 (b : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for i in [0:8] do
    x := x ||| (b.get! (off + i)).toUInt64 <<< (8 * i).toUInt64
  return x

/-- 16 hex digits. -/
def hex16 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: plato_lj_pair_u <input>")
  let bytes ← IO.FS.readBinFile path
  for k in [0:bytes.size / 64] do
    let f (j : Nat) : F64 := F64.ofUInt64 (readU64 bytes (64 * k + 8 * j))
    IO.println (hex16 (F64.toUInt64 (lj_pair_U_compiled (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7))))
  IO.eprintln (← Plato.Runtime.libPath lj_pair_U_compiled.key)
