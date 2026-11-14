import Mathlib

/-!
The loop functions of Base: `Loop.range` over natural numbers and `Loop.rangeU64` over `UInt64`,
with the lemmas the loop transformations use: unfolding one iteration, congruence under the
loop bounds, carrying a map through a loop, and the sum-to-loop rewrites. See "Sums and loops"
in `docs/TRANSFORMATIONS.md`.
-/

namespace Plato.Loop

variable {S T : Type*}

/-- `go body n i s` runs `body` for the `n` indices `i, i+1, …, i+n-1` in order, threading `s`.
Structural on `n`, so it reduces by evaluation. -/
def go (body : ℕ → S → S) : ℕ → ℕ → S → S
  | 0, _, s => s
  | n + 1, i, s => go body n (i + 1) (body i s)

/-- Runs `body` for `i = lo, lo+1, …, hi-1`, threading a state from `init`. No iterations if
`lo ≥ hi`. -/
def range (lo hi : ℕ) (init : S) (body : ℕ → S → S) : S := go body (hi - lo) lo init

theorem go_succ_last (body : ℕ → S → S) (n i : ℕ) (s : S) :
    go body (n + 1) i s = body (i + n) (go body n i s) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [go, ih, go]; congr 1; omega

theorem go_congr {body body' : ℕ → S → S} (n i : ℕ) (s : S)
    (h : ∀ k s, i ≤ k → k < i + n → body k s = body' k s) : go body n i s = go body' n i s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [go, go, h i s le_rfl (by omega)]
    exact ih _ _ fun k s h1 h2 => h k s (by omega) (by omega)

theorem go_map (g : T → S) {body : ℕ → S → S} {body' : ℕ → T → T} (n i : ℕ) (a : T)
    (h : ∀ k x, i ≤ k → k < i + n → body k (g x) = g (body' k x)) :
    go body n i (g a) = g (go body' n i a) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [go, go, h i a le_rfl (by omega)]
    exact ih _ _ fun k s h1 h2 => h k s (by omega) (by omega)

/-- With no indices left, the loop returns its state. -/
theorem range_of_le {lo hi : ℕ} (h : hi ≤ lo) (init : S) (body : ℕ → S → S) :
    range lo hi init body = init := by
  simp [range, Nat.sub_eq_zero_of_le h, go]

/-- One iteration at the front: the loop from `lo` runs `body lo` and continues from `lo + 1`. -/
theorem range_succ {lo hi : ℕ} (h : lo < hi) (init : S) (body : ℕ → S → S) :
    range lo hi init body = range (lo + 1) hi (body lo init) body := by
  unfold range
  obtain ⟨n, hn⟩ : ∃ n, hi - lo = n + 1 := ⟨hi - lo - 1, by omega⟩
  rw [hn, go, show hi - (lo + 1) = n by omega]

/-- One iteration at the back: the loop to `hi + 1` is the loop to `hi`, then `body hi`. -/
theorem range_succ_hi {lo hi : ℕ} (h : lo ≤ hi) (init : S) (body : ℕ → S → S) :
    range lo (hi + 1) init body = body hi (range lo hi init body) := by
  unfold range
  rw [show hi + 1 - lo = (hi - lo) + 1 by omega, go_succ_last, show lo + (hi - lo) = hi by omega]

/-- Bodies that agree on the indices the loop visits give the same loop. -/
theorem range_congr {lo hi : ℕ} {init : S} {body body' : ℕ → S → S}
    (h : ∀ i s, lo ≤ i → i < hi → body i s = body' i s) :
    range lo hi init body = range lo hi init body' :=
  go_congr _ _ _ fun k s h1 h2 => h k s h1 (by omega)

/-- A map `g` commutes with a loop whose body commutes with it: if `body i (g x) = g (body' i x)`
on the visited indices, then `range lo hi (g a) body = g (range lo hi a body')`. -/
theorem range_map (g : T → S) {lo hi : ℕ} (a : T) {body : ℕ → S → S} {body' : ℕ → T → T}
    (h : ∀ i x, lo ≤ i → i < hi → body i (g x) = g (body' i x)) :
    range lo hi (g a) body = g (range lo hi a body') :=
  go_map g _ _ _ fun k x h1 h2 => h k x h1 (by omega)

/-- A sum over `Finset.Ico lo hi` is a loop from `lo` to `hi` that adds each term. -/
theorem sum_Ico_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (lo hi : ℕ) :
    ∑ k ∈ Finset.Ico lo hi, f k = range lo hi 0 (fun k acc => acc + f k) := by
  induction hi with
  | zero => simp [range_of_le]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [Finset.sum_Ico_succ_top h, ih, range_succ_hi h]
    · rw [Finset.Ico_eq_empty (by omega), range_of_le (by omega), Finset.sum_empty]

/-- `sum_to_loop`: a sum over `Fin N` whose terms use the index only as a natural number becomes
a loop from 0 to `N` with an accumulator. Exact. -/
theorem sum_to_loop {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ i : Fin N, f ↑i = range 0 N 0 (fun i acc => acc + f i) := by
  rw [Fin.sum_univ_eq_sum_range f N, Finset.range_eq_Ico, sum_Ico_eq_range]

/-- `filtered_sum_to_bounds`: a sum over the `j : Fin N` with `i < j` becomes a loop from
`i + 1` to `N`, with no test in the body. Exact. -/
theorem filtered_sum_to_bounds {M : Type*} [AddCommMonoid M] {N : ℕ} (i : Fin N) (f : ℕ → M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), f ↑j =
      range (↑i + 1) N 0 (fun j acc => acc + f j) := by
  simp only [Finset.sum_filter, Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) < j then f j else 0) N, ← Finset.sum_filter,
    ← sum_Ico_eq_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- `accumulator_thread`: an inner loop that sums from 0 and is then added to `a` instead starts
from `a`. Exact over an additive monoid; it reassociates the additions, so it runs over ℝ. -/
theorem accumulator_thread {M : Type*} [AddCommMonoid M] (a : M) (lo hi : ℕ) (f : ℕ → M) :
    a + range lo hi 0 (fun j acc => acc + f j) = range lo hi a (fun j acc => acc + f j) := by
  have key : ∀ n i b, a + go (fun j acc => acc + f j) n i b = go (fun j acc => acc + f j) n i (a + b) := by
    intro n
    induction n with
    | zero => intro i b; rfl
    | succ n ih => intro i b; rw [go, go, ih, add_assoc]
  rw [range, range, key, add_zero]

/-- Runs `body` for `i = lo, lo+1, …, hi-1` as `UInt64` values, threading a state. Defined
through `range` on the natural-number values, so no counter ever wraps. -/
def rangeU64 (lo hi : UInt64) (init : S) (body : UInt64 → S → S) : S :=
  range lo.toNat hi.toNat init (fun i s => body i.toUInt64 s)

/-- With no indices left, the `UInt64` loop returns its state. -/
theorem rangeU64_of_le {lo hi : UInt64} (h : hi ≤ lo) (init : S) (body : UInt64 → S → S) :
    rangeU64 lo hi init body = init :=
  range_of_le (UInt64.le_iff_toNat_le.mp h) _ _

/-- One iteration of the `UInt64` loop at the front. -/
theorem rangeU64_succ {lo hi : UInt64} (h : lo < hi) (init : S) (body : UInt64 → S → S) :
    rangeU64 lo hi init body = rangeU64 (lo + 1) hi (body lo init) body := by
  have h' := UInt64.lt_iff_toNat_lt.mp h
  have hlt : lo.toNat + 1 < 2 ^ 64 := by have := hi.toNat_lt; omega
  unfold rangeU64
  rw [range_succ h', UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hlt]
  rw [show lo.toNat.toUInt64 = lo from UInt64.ofNat_toNat]

/-- A loop over natural numbers below `2^64` is the `UInt64` loop on the converted bounds, with the
body reading its counter back as a natural number. -/
theorem range_eq_rangeU64 {lo hi : ℕ} (hlo : lo ≤ hi) (h : hi < 2 ^ 64) (init : S)
    (body : ℕ → S → S) :
    range lo hi init body = rangeU64 lo.toUInt64 hi.toUInt64 init (fun i s => body i.toNat s) := by
  unfold rangeU64
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]
  apply range_congr
  intro i s _ h2
  show body i s = body i.toUInt64.toNat s
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

end Plato.Loop
