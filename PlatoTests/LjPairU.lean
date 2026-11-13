import «lj_pair_U»
import Plato.Report

/-! Tests for the `lj_pair_U` compilation: the certificate of the compiled stage uses `Round64`
exactly 16 times and no other rule, and the compiled stage's type is that of the float stage. -/

open Plato

example : lj_pair_U.s9.cert.uses.length = 16 := by decide
example : lj_pair_U.s9.cert.UsesOnly ["Round64"] := by decide

#guard_msgs (drop info) in
#plato_report lj_pair_U.s9

example : lj_pair_U.s9.llvm.blocks.length = 1 := rfl
