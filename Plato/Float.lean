import Mathlib

/-!
The float model: IEEE-754 binary formats as bit patterns, read as reals.

`Flt e m` is a pattern of `1 + e + m` bits. Each arithmetic operation is the real operation
followed by rounding to a nearest finite pattern, ties to even, with IEEE's rule for the sign
of a zero result. See the float model in `docs/SPEC.md`.
-/

/-- A floating-point bit pattern with `e` exponent bits and `m` mantissa bits, plus a sign bit. -/
structure Flt (e m : ℕ) where
  /-- The raw bits: mantissa in the low `m` bits, then the exponent, then the sign. -/
  bits : BitVec (1 + e + m)
  deriving DecidableEq

/-- IEEE-754 binary64. -/
abbrev F64 := Flt 11 52

/-- IEEE-754 binary32. -/
abbrev F32 := Flt 8 23

namespace Flt

variable {e m : ℕ}

instance : Fintype (Flt e m) :=
  Fintype.ofEquiv (BitVec (1 + e + m)) ⟨Flt.mk, Flt.bits, fun _ => rfl, fun _ => rfl⟩

/-- The mantissa field, without the hidden bit. -/
def mant (x : Flt e m) : ℕ := (x.bits.extractLsb' 0 m).toNat

/-- The biased exponent field. -/
def expo (x : Flt e m) : ℕ := (x.bits.extractLsb' m e).toNat

/-- The sign bit; `true` means negative. -/
def sign (x : Flt e m) : Bool := x.bits.getLsbD (e + m)

/-- The exponent bias, `2^(e-1) - 1`. -/
def bias (e : ℕ) : ℤ := 2 ^ (e - 1) - 1

/-- A pattern is finite when its exponent field is not all ones, i.e. it is not an infinity or NaN. -/
def IsFinite (x : Flt e m) : Prop := x.expo ≠ 2 ^ e - 1

instance (x : Flt e m) : Decidable x.IsFinite := inferInstanceAs (Decidable (_ ≠ _))

/-- A finite pattern as (sign, integer significand `M`, exponent `E`), with value `±M * 2^E`.
A zero exponent field is subnormal: no hidden bit, and the exponent of field value 1.
Computable, so the value of a concrete pattern is found by `decide`. -/
def decode (x : Flt e m) : Option (Bool × ℕ × ℤ) :=
  if x.expo = 2 ^ e - 1 then none
  else if x.expo = 0 then some (x.sign, x.mant, 1 - bias e - m)
  else some (x.sign, x.mant + 2 ^ m, x.expo - bias e - m)

/-- The real value of a pattern. Infinities and NaN read as 0. -/
noncomputable def toReal (x : Flt e m) : ℝ :=
  match x.decode with
  | none => 0
  | some (s, M, E) => (if s then -1 else 1) * M * (2 : ℝ) ^ E

/-- The value of a pattern whose decoding is known. -/
theorem toReal_of_decode {x : Flt e m} {s : Bool} {M : ℕ} {E : ℤ} (h : x.decode = some (s, M, E)) :
    x.toReal = (if s then -1 else 1) * M * (2 : ℝ) ^ E := by
  simp [toReal, h]

/-- Whether a pattern reads as a positive real: a finite, positive, nonzero pattern. Computable. -/
def isPos (x : Flt e m) : Bool :=
  match x.decode with
  | some (false, M, _) => decide (0 < M)
  | _ => false

/-- A pattern reads as a positive real exactly when `isPos` says so. -/
theorem toReal_pos_iff (x : Flt e m) : 0 < x.toReal ↔ x.isPos = true := by
  unfold toReal isPos
  rcases x.decode with _ | ⟨_ | _, M, E⟩
  · simp
  · have h2 : (0 : ℝ) < 2 ^ E := zpow_pos two_pos E
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, decide_eq_true_eq]
    constructor
    · intro h; by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; simp [h0] at h
    · intro h; exact mul_pos (by exact_mod_cast h) h2
  · have h2 : (0 : ℝ) < 2 ^ E := zpow_pos two_pos E
    simp only [↓reduceIte, neg_mul, one_mul, Left.neg_pos_iff, Bool.false_eq_true, iff_false, not_lt]
    exact mul_nonneg (by positivity) h2.le

/-- `0 < x.toReal` decided through `isPos`, so that it is computable. -/
instance (priority := high) (x : Flt e m) : Decidable (0 < x.toReal) :=
  decidable_of_iff _ (toReal_pos_iff x).symm

/-- The finite patterns. -/
def finites : Finset (Flt e m) := Finset.univ.filter IsFinite

/-- The order in which `ofReal r` prefers patterns: nearest to `r` first, then an even mantissa,
then a positive sign. -/
noncomputable def roundKey (r : ℝ) (x : Flt e m) : ℝ ×ₗ Bool ×ₗ Bool :=
  toLex (|x.toReal - r|, toLex (decide (x.mant % 2 = 1), x.sign))

/-- `r` rounded to the format: the finite pattern that minimizes `roundKey r`. This is
round-to-nearest, ties to even, with a zero rounded to +0. Above the largest finite value it
gives that value, not infinity. A format with no finite patterns maps everything to bits 0. -/
noncomputable def ofReal (r : ℝ) : Flt e m :=
  if h : (finites : Finset (Flt e m)).Nonempty then
    Classical.choose (Finset.exists_min_image finites (roundKey r) h)
  else ⟨0⟩

/-- `r` rounded to the format and read back as a real. -/
noncomputable def rnd (e m : ℕ) (r : ℝ) : ℝ := (ofReal r : Flt e m).toReal

/-- The zero pattern with sign `s`. -/
def zero (s : Bool) : Flt e m := ⟨if s then BitVec.twoPow _ (e + m) else 0⟩

/-- IEEE's sign rule for a zero result: if the rounded value `z` of the real result `r` is zero,
its sign is that of `r`, or `s` when `r` is exactly zero. -/
noncomputable def signZero (r : ℝ) (s : Bool) (z : Flt e m) : Flt e m :=
  if z.toReal = 0 then zero (if r = 0 then s else decide (r < 0)) else z

/-- Addition: the real sum, rounded. An exact zero sum is -0 only when both operands are negative. -/
noncomputable def add (a b : Flt e m) : Flt e m :=
  let r := a.toReal + b.toReal
  signZero r (a.sign && b.sign) (ofReal r)

/-- Subtraction: the real difference, rounded. An exact zero is -0 only for `-0 - +0`. -/
noncomputable def sub (a b : Flt e m) : Flt e m :=
  let r := a.toReal - b.toReal
  signZero r (a.sign && !b.sign) (ofReal r)

/-- Multiplication: the real product, rounded. A zero result has the xor of the operand signs. -/
noncomputable def mul (a b : Flt e m) : Flt e m :=
  let r := a.toReal * b.toReal
  signZero r (a.sign ^^ b.sign) (ofReal r)

/-- Division: the real quotient, rounded. A zero result has the xor of the operand signs.
Uses Lean's real division, so dividing by zero gives zero; hardware differs there. -/
noncomputable def div (a b : Flt e m) : Flt e m :=
  let r := a.toReal / b.toReal
  signZero r (a.sign ^^ b.sign) (ofReal r)

/-- Negation: flips the sign bit. Exact, and equal to LLVM's `fneg` on every pattern. -/
def neg (a : Flt e m) : Flt e m := ⟨a.bits ^^^ BitVec.twoPow _ (e + m)⟩

noncomputable instance : Add (Flt e m) := ⟨add⟩
noncomputable instance : Sub (Flt e m) := ⟨sub⟩
noncomputable instance : Mul (Flt e m) := ⟨mul⟩
noncomputable instance : Div (Flt e m) := ⟨div⟩
instance : Neg (Flt e m) := ⟨neg⟩

/-- The rounded pattern is finite and no farther from `r` than any finite pattern, provided the
format has a finite pattern. -/
theorem ofReal_nearest (r : ℝ) (hne : (finites : Finset (Flt e m)).Nonempty) :
    (ofReal r : Flt e m).IsFinite ∧ ∀ y : Flt e m, y.IsFinite →
      |(ofReal r : Flt e m).toReal - r| ≤ |y.toReal - r| := by
  have hc := Classical.choose_spec (Finset.exists_min_image finites (roundKey r) hne)
  simp only [ofReal, hne]
  refine ⟨(Finset.mem_filter.1 hc.1).2, fun y hy => ?_⟩
  have hk := hc.2 y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  simp only [roundKey] at hk
  rcases (Prod.Lex.toLex_le_toLex).1 hk with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- Rounding a value that a finite pattern represents leaves it unchanged. -/
theorem rnd_toReal (x : Flt e m) (hx : x.IsFinite) : rnd e m x.toReal = x.toReal := by
  have hne : (finites : Finset (Flt e m)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  have h := (ofReal_nearest x.toReal hne).2 x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- The bit `e + m` alone, as a number below `2^(1 + e + m)`. -/
private theorem two_pow_mod (e m : ℕ) : 2 ^ (e + m) % 2 ^ (1 + e + m) = 2 ^ (e + m) :=
  Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- A zero pattern of either sign reads as 0. -/
theorem toReal_zero (s : Bool) : (zero s : Flt e m).toReal = 0 := by
  have hm : (zero s : Flt e m).mant = 0 := by
    cases s
    · simp [zero, mant]
    · simp only [zero, mant, ite_true]
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_twoPow, two_pow_mod, Nat.shiftRight_zero]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have he : (zero s : Flt e m).expo = 0 := by
    cases s
    · simp [zero, expo]
    · simp only [zero, expo, ite_true]
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_twoPow, two_pow_mod, Nat.shiftRight_eq_div_pow,
        pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos m), Nat.mod_self]
  unfold toReal decode
  split_ifs <;> simp [hm]

/-- Changing the sign of a zero result does not change its real value. -/
theorem toReal_signZero (r : ℝ) (s : Bool) (z : Flt e m) : (signZero r s z).toReal = z.toReal := by
  unfold signZero
  split_ifs with h <;> simp [h, toReal_zero]

/-- The real value of a sum is the rounded real sum. -/
theorem toReal_add (a b : Flt e m) : (a + b).toReal = rnd e m (a.toReal + b.toReal) :=
  toReal_signZero _ _ _

/-- The real value of a difference is the rounded real difference. -/
theorem toReal_sub (a b : Flt e m) : (a - b).toReal = rnd e m (a.toReal - b.toReal) :=
  toReal_signZero _ _ _

/-- The real value of a product is the rounded real product. -/
theorem toReal_mul (a b : Flt e m) : (a * b).toReal = rnd e m (a.toReal * b.toReal) :=
  toReal_signZero _ _ _

/-- The real value of a quotient is the rounded real quotient. -/
theorem toReal_div (a b : Flt e m) : (a / b).toReal = rnd e m (a.toReal / b.toReal) :=
  toReal_signZero _ _ _

/-- Folding: a rounded real sum of two floats is their float sum. -/
theorem rnd_add_toReal (a b : Flt e m) : rnd e m (a.toReal + b.toReal) = (a + b).toReal :=
  (toReal_add a b).symm

/-- Folding: a rounded real difference of two floats is their float difference. -/
theorem rnd_sub_toReal (a b : Flt e m) : rnd e m (a.toReal - b.toReal) = (a - b).toReal :=
  (toReal_sub a b).symm

/-- Folding: a rounded real product of two floats is their float product. -/
theorem rnd_mul_toReal (a b : Flt e m) : rnd e m (a.toReal * b.toReal) = (a * b).toReal :=
  (toReal_mul a b).symm

/-- Folding: a rounded real quotient of two floats is their float quotient. -/
theorem rnd_div_toReal (a b : Flt e m) : rnd e m (a.toReal / b.toReal) = (a / b).toReal :=
  (toReal_div a b).symm

/-- The value of a pattern that decodes to a positive sign, significand `n * 2^k` and exponent
`-k` is the natural number `n`. The side conditions are decidable, so `const_exact` proves
them by `decide`. -/
theorem toReal_eq_nat {x : Flt e m} {M n k : ℕ} {E : ℤ} (h : x.decode = some (false, M, E))
    (hE : E = -(k : ℤ)) (hM : M = n * 2 ^ k) : x.toReal = n := by
  rw [toReal_of_decode h, hE, hM]
  simp only [Bool.false_eq_true, ite_false, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    zpow_neg, zpow_natCast]
  field_simp

/-- The sign of a zero pattern is its sign bit. -/
theorem sign_zero (s : Bool) : (zero s : Flt e m).sign = s := by
  cases s <;> simp [zero, sign, BitVec.getLsbD_twoPow]

/-- The zero patterns are finite, given an exponent field. -/
theorem isFinite_zero (he : 0 < e) (s : Bool) : (zero s : Flt e m).IsFinite := by
  have hex : (zero s : Flt e m).expo = 0 := by
    cases s
    · simp [zero, expo]
    · simp only [zero, expo, ite_true]
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_twoPow, two_pow_mod, Nat.shiftRight_eq_div_pow,
        pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos m), Nat.mod_self]
  unfold IsFinite
  rw [hex]
  have := Nat.one_lt_two_pow (n := e) (by omega)
  omega

/-- A non-finite pattern reads as 0. -/
theorem toReal_of_not_finite {x : Flt e m} (h : ¬ x.IsFinite) : x.toReal = 0 := by
  simp only [IsFinite, not_not] at h
  simp [toReal, decode, h]

/-- Rounding 0 gives 0, given an exponent field. -/
theorem rnd_zero (he : 0 < e) : rnd e m 0 = 0 := by
  have := rnd_toReal (zero false : Flt e m) (isFinite_zero he false)
  rwa [toReal_zero] at this

/-- `ofReal r` is a finite pattern of least `roundKey r`. -/
theorem ofReal_min {r : ℝ} (hne : (finites : Finset (Flt e m)).Nonempty) :
    ∀ y ∈ (finites : Finset (Flt e m)), roundKey r (ofReal r : Flt e m) ≤ roundKey r y := by
  have hc := Classical.choose_spec (Finset.exists_min_image finites (roundKey r) hne)
  simp only [ofReal, hne, dite_true]
  exact hc.2

/-- A real that rounds to zero rounds to +0: `ofReal` prefers a positive sign. -/
theorem sign_ofReal_of_zero (he : 0 < e) {r : ℝ} (h : (ofReal r : Flt e m).toReal = 0) :
    (ofReal r : Flt e m).sign = false := by
  have hz : zero false ∈ (finites : Finset (Flt e m)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, isFinite_zero he false⟩
  have hk := ofReal_min (r := r) ⟨_, hz⟩ _ hz
  have hm0 : (zero false : Flt e m).mant = 0 := by simp [zero, mant]
  cases hs : (ofReal r : Flt e m).sign
  · rfl
  · exfalso
    simp only [roundKey, h, toReal_zero, hm0, sign_zero, hs, Nat.zero_mod,
      Prod.Lex.toLex_le_toLex] at hk
    rcases hk with h1 | ⟨-, h2 | ⟨-, h3⟩⟩
    · exact lt_irrefl _ h1
    · revert h2; cases decide ((ofReal r : Flt e m).mant % 2 = 1) <;> decide
    · exact absurd h3 (by decide)

/-- A float whose value rounds to 0 has value 0. -/
theorem toReal_eq_zero_of_rnd {a : Flt e m} (h : rnd e m a.toReal = 0) : a.toReal = 0 := by
  by_cases hf : a.IsFinite
  · rwa [rnd_toReal a hf] at h
  · exact toReal_of_not_finite hf

/-- `fused_update`: `u + d * ofReal (a - u)`, with the difference rounded without IEEE's sign rule,
is `u + d * (a - u)`, as patterns. This lets a difference of an opaque real `a` and a float fold
after `a` becomes a float. Exact. -/
theorem add_mul_ofReal_sub (he : 0 < e) (u d a : Flt e m) :
    u + d * ofReal (a.toReal - u.toReal) = u + d * (a - u) := by
  set r := a.toReal - u.toReal with hr
  have hsub : a - u = signZero r (a.sign && !u.sign) (ofReal r) := rfl
  by_cases hz : (ofReal r : Flt e m).toReal = 0
  · have h0 : (ofReal 0 : Flt e m).toReal = 0 := rnd_zero he
    have hmul : ∀ w : Flt e m, w.toReal = 0 → d * w = zero (d.sign ^^ w.sign) := by
      intro w hw
      show signZero _ _ _ = _
      simp [signZero, hw, h0]
    have hadd : ∀ t : Bool, u + zero t =
        signZero u.toReal (u.sign && t) (ofReal u.toReal) := by
      intro t
      show signZero _ _ _ = _
      simp [toReal_zero, sign_zero]
    rw [hsub]
    simp only [signZero, hz, ite_true]
    rw [hmul _ hz, hmul _ (toReal_zero _), sign_zero, sign_ofReal_of_zero he hz, hadd, hadd]
    unfold signZero
    by_cases hu : u.toReal = 0
    · cases hus : u.sign
      · simp
      · have ha : a.toReal = 0 := by
          apply toReal_eq_zero_of_rnd
          have : r = a.toReal := by rw [hr, hu, sub_zero]
          rw [← this]; exact hz
        have : r = 0 := by rw [hr, hu, ha, sub_zero]
        simp [this]
    · simp [hu]
  · rw [hsub]
    simp [signZero, hz]

/-- A NaN: exponent field all ones and a nonzero mantissa. -/
def isNaN (x : Flt e m) : Bool := x.expo == 2 ^ e - 1 && x.mant != 0

/-- A zero of either sign: exponent and mantissa fields both 0. -/
def isZero (x : Flt e m) : Bool := x.expo == 0 && x.mant == 0

/-- IEEE's unordered-or-not-equal comparison, LLVM's `fcmp une`: true when either operand is NaN,
or when they differ as numbers, with +0 equal to -0. -/
def une (a b : Flt e m) : Bool := a.isNaN || b.isNaN || !(a.bits == b.bits || (a.isZero && b.isZero))

/-- The zero patterns have exponent and mantissa fields 0. -/
theorem expo_mant_zero (s : Bool) : (zero s : Flt e m).expo = 0 ∧ (zero s : Flt e m).mant = 0 := by
  constructor
  · cases s
    · simp [zero, expo]
    · simp only [zero, expo, ite_true]
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_twoPow, two_pow_mod, Nat.shiftRight_eq_div_pow,
        pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos m), Nat.mod_self]
  · cases s
    · simp [zero, mant]
    · simp only [zero, mant, ite_true]
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_twoPow, two_pow_mod, Nat.shiftRight_zero]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))

/-- A finite pattern reads as 0 exactly when it is a zero. -/
theorem toReal_eq_zero_iff {x : Flt e m} (hx : x.IsFinite) : x.toReal = 0 ↔ x.isZero = true := by
  unfold IsFinite at hx
  simp only [isZero, Bool.and_eq_true, beq_iff_eq]
  by_cases h0 : x.expo = 0
  · have hd : x.decode = some (x.sign, x.mant, 1 - bias e - m) := by
      have hx' : (0 : ℕ) ≠ 2 ^ e - 1 := h0 ▸ hx
      unfold decode; simp only [h0, hx', ↓reduceIte]
    rw [toReal_of_decode hd]
    simp only [h0, true_and]
    have h2 : (2 : ℝ) ^ (1 - bias e - (m : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
    split_ifs <;> simp [h2]
  · have hd : x.decode = some (x.sign, x.mant + 2 ^ m, x.expo - bias e - m) := by
      unfold decode; simp only [hx, h0, ↓reduceIte]
    rw [toReal_of_decode hd]
    simp only [h0, false_and, iff_false]
    have h2 : (2 : ℝ) ^ ((x.expo : ℤ) - bias e - (m : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
    have hM : ((x.mant : ℝ) + 2 ^ m) ≠ 0 := by positivity
    split_ifs
    · simp only [neg_mul, one_mul, neg_eq_zero, mul_eq_zero, h2, or_false]; push_cast; exact hM
    · simp [h2, hM]

/-- For a finite pattern, `une x 0` is `x.toReal ≠ 0`. -/
theorem une_zero_iff (he : 0 < e) {x : Flt e m} (hx : x.IsFinite) :
    une x (zero false) = true ↔ x.toReal ≠ 0 := by
  have hnan : x.isNaN = false := by simp [isNaN]; intro h; exact absurd h hx
  have hz := expo_mant_zero (e := e) (m := m) false
  have hnan0 : (zero false : Flt e m).isNaN = false := by
    simp only [isNaN, hz.1]; have := Nat.one_lt_two_pow (n := e) (by omega); simp; omega
  have hzz : (zero false : Flt e m).isZero = true := by simp [isZero, hz.1, hz.2]
  rw [ne_eq, toReal_eq_zero_iff hx]
  simp only [une, hnan, hnan0, hzz, Bool.false_or, Bool.and_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro h; simp [h.2]
  · intro h
    refine ⟨fun hb => ?_, by simpa using h⟩
    have : x = zero false := by cases x; cases hb; rfl
    rw [this] at h; exact h hzz

/-- The result of a rounding with IEEE's sign rule is finite, given an exponent field. -/
theorem isFinite_signZero (he : 0 < e) (r : ℝ) (s : Bool) (r' : ℝ) :
    (signZero r s (ofReal r' : Flt e m)).IsFinite := by
  have hne : (finites : Finset (Flt e m)).Nonempty :=
    ⟨zero false, Finset.mem_filter.2 ⟨Finset.mem_univ _, isFinite_zero he false⟩⟩
  unfold signZero
  by_cases h : (ofReal r' : Flt e m).toReal = 0
  · simp only [h, ↓reduceIte]; exact isFinite_zero he _
  · simp only [h, ↓reduceIte]; exact (ofReal_nearest r' hne).1

/-- Float sums are finite in the model, given an exponent field. -/
theorem isFinite_add (he : 0 < e) (a b : Flt e m) : (a + b).IsFinite :=
  isFinite_signZero he (a.toReal + b.toReal) _ (a.toReal + b.toReal)
/-- Float differences are finite in the model, given an exponent field. -/
theorem isFinite_sub (he : 0 < e) (a b : Flt e m) : (a - b).IsFinite :=
  isFinite_signZero he (a.toReal - b.toReal) _ (a.toReal - b.toReal)
/-- Float products are finite in the model, given an exponent field. -/
theorem isFinite_mul (he : 0 < e) (a b : Flt e m) : (a * b).IsFinite :=
  isFinite_signZero he (a.toReal * b.toReal) _ (a.toReal * b.toReal)
/-- Float quotients are finite in the model, given an exponent field. -/
theorem isFinite_div (he : 0 < e) (a b : Flt e m) : (a / b).IsFinite :=
  isFinite_signZero he (a.toReal / b.toReal) _ (a.toReal / b.toReal)

/-- A float sum reads as nonzero exactly when `une` with +0 holds. -/
theorem toReal_add_ne_zero_iff (he : 0 < e) (a b : Flt e m) :
    (a + b).toReal ≠ 0 ↔ une (a + b) (zero false) = true :=
  (une_zero_iff he (isFinite_add he a b)).symm

end Flt

/-- An `F64` from its bits as a `UInt64`, the form used by memory and by Lean's `Float.toBits`. -/
def F64.ofUInt64 (u : UInt64) : F64 := ⟨u.toBitVec⟩

/-- The bits of an `F64` as a `UInt64`. -/
def F64.toUInt64 (x : F64) : UInt64 := ⟨x.bits⟩

/-- An `F32` from its bits as a `UInt32`. -/
def F32.ofUInt32 (u : UInt32) : F32 := ⟨u.toBitVec⟩

/-- The bits of an `F32` as a `UInt32`. -/
def F32.toUInt32 (x : F32) : UInt32 := ⟨x.bits⟩

/-- An `F64` rounded to binary32, LLVM's `fptrunc`: its real value rounded to the nearest finite
`F32`, ties to even. -/
noncomputable def F32.ofF64 (x : F64) : F32 := Flt.ofReal x.toReal

/-- Lean's `Float` with the same bits; used only at the native boundary. -/
def F64.toFloat (x : F64) : Float := Float.ofBits x.toUInt64

/-- The `F64` with the bits of a Lean `Float`; used only at the native boundary. -/
def F64.ofFloat (x : Float) : F64 := F64.ofUInt64 x.toBits

/-- Shows an `F64` as the Lean `Float` with the same bits. -/
instance : Repr F64 where
  reprPrec x p := reprPrec x.toFloat p
