import «lj_pair_U»
import Plato.Report

/-! Tests for the `lj_pair_U` compilation: the certificate uses `Round64` exactly 16 times and no other rule. -/

open Plato

example : lj_pair_U.s8.cert.uses.length = 16 := by decide
example : lj_pair_U.s8.cert.UsesOnly ["Round64"] := by decide

#guard_msgs (drop info) in
#plato_report lj_pair_U.s8
