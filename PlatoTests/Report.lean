import «lj_U»
import Plato.Report

/-! Tests for the trust report: the preconditions of `lj_U_compiled` are its size bound. -/

open Lean Meta

run_meta do
  let ps ← Plato.preconditions `lj_U_compiled
  unless ps == ["16 * (N * N) + 24 * N < 2 ^ 64"] do throwError "unexpected preconditions {ps}"
