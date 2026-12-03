import «newton_forward»

/-!
Result driver for the trajectory: `plato_trajectory <input>`. The input holds `n`, the number of
steps and `dt`, then σ (n×n), ε (n×n), positions (3n) and velocities (3n), as little-endian f64,
as for the Rust driver `trajectory`. Prints the bits, in hex, of the flag (0 or 1), then of each
final position and velocity of `newton_forward_compiled`, then the path of its compiled shared
library on stderr. Timing is done by the Rust driver, which loads that library and calls the
native code.
-/

open Plato

/-- 16 hex digits. -/
def hex16 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: plato_trajectory <input>")
  let bytes ← IO.FS.readBinFile path
  let num (k : Nat) := Float.ofBits (bytes.extract (8 * k) (8 * k + 8)).toUInt64LE!
  let n := (num 0).toUInt64.toNat
  let steps := (num 1).toUInt64.toNat
  let dt : F64 := F64.ofUInt64 (num 2).toBits
  let part (off len : Nat) := bytes.extract (24 + 8 * off) (24 + 8 * (off + len))
  let some σ := PackedArray.ofBytes? (n * n) (part 0 (n * n)) | throw (IO.userError "bad σ")
  let some ε := PackedArray.ofBytes? (n * n) (part (n * n) (n * n)) | throw (IO.userError "bad ε")
  let some pos := PackedArray.ofBytes? (3 * n) (part (2 * n * n) (3 * n))
    | throw (IO.userError "bad positions")
  let some vel := PackedArray.ofBytes? (3 * n) (part (2 * n * n + 3 * n) (3 * n))
    | throw (IO.userError "bad velocities")
  if h : 16 * (n * n) + 24 * n < 2 ^ 64 then
    if hs : steps < 2 ^ 64 then
      if hdt : 0 < dt.toReal then
        let (ok, x, u) := newton_forward_compiled n h σ ε pos vel steps hs dt hdt
        IO.println (hex16 (if ok then 1 else 0))
        for k in [0:3 * n] do
          IO.println (hex16 (F64.toUInt64 (x.get k)))
        for k in [0:3 * n] do
          IO.println (hex16 (F64.toUInt64 (u.get k)))
      else throw (IO.userError "dt is not positive")
    else throw (IO.userError "too many steps")
  else throw (IO.userError "n too large")
  IO.eprintln (← Plato.Runtime.libPath newton_forward_compiled.key)
