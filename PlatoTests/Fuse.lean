import Plato

/-! Tests for `float_lets`, `loop_fuse` and `cse_lets`. -/

open Plato

plato_start fuseTest.s0 := fun (n x : ℕ) =>
  (Loop.range 0 n 0 (fun i a => a + i), Loop.range 0 n x (fun i b => b * i))

plato_stage fuseTest.s1 := fuseTest.s0 by loop_fuse

/-- Two loops over the same indices become one loop over the pair. -/
example : fuseTest.s1 = fun n x =>
    let w := Loop.range 0 n (0, x) (fun i p => (p.1 + i, p.2 * i)); (w.1, w.2) := rfl

plato_start floatTest.s0 := fun (x : ℕ) => ((let y := x + 1; y * y), x)

plato_stage floatTest.s1 := floatTest.s0 by float_lets

/-- The `let` leaves the pair. -/
example : floatTest.s1 = fun x => let y := x + 1; (y * y, x) := rfl

plato_start floatTest2.s0 := fun (x : ℕ) =>
  ((let m := (let y := x + 1; (y, y * x)).1; m + 1), x)

plato_stage floatTest2.s1 := floatTest2.s0 by float_lets

/-- The `let` leaves the projection and then the outer `let`'s value. -/
example : floatTest2.s1 = fun x => let y := x + 1; let m := (y, y * x).1; (m + 1, x) := rfl

plato_start bindTest.s0 := fun (n : ℕ) =>
  (Loop.range 0 n (Loop.range 0 n 0 (fun i a => a + i), 1) (fun i p => (p.1 + i, p.2 * i))).1 + 1

plato_stage bindTest.s1 := bindTest.s0 by bind_loops

/-- Each nested loop gets a `let`, the inner one first. -/
example : bindTest.s1 = fun n =>
    let w := Loop.range 0 n 0 (fun i a => a + i)
    let w_1 := Loop.range 0 n (w, 1) (fun i p => (p.1 + i, p.2 * i))
    w_1.1 + 1 := rfl

plato_start cseTest.s0 := fun (x : ℕ) => ((let y := x + 1; (x + 1) * y), x)

plato_stage cseTest.s1 := cseTest.s0 by cse_lets

/-- The recomputed `x + 1` becomes `y`. -/
example : cseTest.s1 = fun x => ((let y := x + 1; y * y), x) := rfl

/-- The number of full applications of `HAdd.hAdd` in `e`. -/
def countAdds : Lean.Expr → Nat
  | e@(.app f a) => (if e.isAppOfArity ``HAdd.hAdd 6 then 1 else 0) + countAdds f + countAdds a
  | .lam _ t b _ | .forallE _ t b _ => countAdds t + countAdds b
  | .letE _ t v b _ => countAdds t + countAdds v + countAdds b
  | .mdata _ b => countAdds b
  | _ => 0

-- The stages are rewritten, not only equal by definition: the `let` is outermost in
-- `floatTest.s1`, and `cseTest.s1` adds once.
open Lean Meta in
run_meta do
  let f ← getConstInfoDefn ``floatTest.s1
  unless f.value.bindingBody!.isLet do throwError "float_lets did not move the let"
  let f2 ← getConstInfoDefn ``floatTest2.s1
  unless f2.value.bindingBody!.letValue!.isAppOf ``HAdd.hAdd do
    throwError "float_lets did not move the let out of the projection"
  let b ← getConstInfoDefn ``bindTest.s1
  unless b.value.bindingBody!.isLet && b.value.bindingBody!.letBody!.isLet do
    throwError "bind_loops did not bind both loops"
  let c ← getConstInfoDefn ``cseTest.s1
  let adds := countAdds c.value
  unless adds == 1 do throwError "cse_lets left {adds} additions"
