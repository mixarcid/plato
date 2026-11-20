import Plato.Promote

/-! Tests for `promote_slots`: a slot written in a loop moves into the loop state, and a loop whose
writes may hit the slot is left alone. -/

open Plato

/-- Slot `k` is incremented in every iteration, and the elements from `k + 1` on are written too:
the slot is promoted, the other writes stay on the array. -/
example (n k : ℕ) (x : PackedArray F64 (n + k + 1)) (c : F64) :
    Loop.range (k + 1) (n + k + 1) x (fun j x =>
      let s := x.set k (x.get k + c)
      s.set j (s.get j - c)) =
    let p := Loop.range (k + 1) (n + k + 1) (x.get k, x) (fun j p =>
      (p.1 + c, p.2.set j (p.2.get j - c)))
    p.2.set k p.1 := by
  conv_lhs => promote_slots

/-- Here the other write's index may equal the slot (`j` ranges from 0), so `omega` cannot prove
them distinct and the tactic fails. -/
example (n k : ℕ) (x : PackedArray F64 (n + k + 1)) (c : F64) :
    Loop.range 0 (n + k + 1) x (fun j x =>
      let s := x.set k (x.get k + c)
      s.set j (s.get j - c)) =
    Loop.range 0 (n + k + 1) x (fun j x =>
      let s := x.set k (x.get k + c)
      s.set j (s.get j - c)) := by
  fail_if_success conv_lhs => promote_slots
  rfl
