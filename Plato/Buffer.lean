import Plato.Float

/-!
Buffers: Base's memory. A buffer is a `ByteArray`, one per array, and a type stored in buffers is
an instance of `Storable`, which encodes it as a fixed number of bytes. Reads are total (0 past
the end), and a write that does not fit leaves the buffer unchanged; the lowering theorem proves
the accesses of a compiled function in bounds. Also `PackedArray α n`, an array of `n` values of
`α` in a buffer, and `F64Array n`. See "Memory model and data layout" in `docs/SPEC.md`.
-/

namespace Plato

/-- A type stored as a fixed number of bytes. -/
class Storable (α : Type) where
  /-- The number of bytes. -/
  size : ℕ
  /-- The bytes of a value. -/
  encode : α → Vector UInt8 size
  /-- The value of some bytes. -/
  decode : Vector UInt8 size → α
  /-- Decoding the bytes of a value gives the value back. -/
  decode_encode : ∀ x, decode (encode x) = x
  /-- Encoding the value of some bytes gives the bytes back: every byte pattern is a value. -/
  encode_decode : ∀ v, encode (decode v) = v

end Plato

namespace ByteArray

open Plato

/-- The byte at `a`, or 0 past the end. -/
def byteAt (b : ByteArray) (a : ℕ) : UInt8 := if h : a < b.size then b[a] else 0

/-- The `n` bytes from `a`, 0 past the end. -/
def readBytes (b : ByteArray) (a n : ℕ) : Vector UInt8 n := Vector.ofFn fun i => b.byteAt (a + i)

/-- `b` with the bytes from `a` replaced by `v`, or `b` if they do not fit. This is the meaning of
a write; compiled code writes in place. -/
def writeBytes (b : ByteArray) (a : ℕ) {n : ℕ} (v : Vector UInt8 n) : ByteArray :=
  if a + n ≤ b.size then
    ⟨Array.ofFn fun j : Fin b.size => if h : a ≤ j.1 ∧ j.1 < a + n then v[j.1 - a] else b[j.1]⟩
  else b

/-- The value of type `α` at byte `a`. -/
def read (b : ByteArray) (α : Type) [Storable α] (a : ℕ) : α :=
  Storable.decode (b.readBytes a (Storable.size α))

/-- `b` with `x` written at byte `a`, or `b` if it does not fit. -/
def write {α : Type} [Storable α] (b : ByteArray) (a : ℕ) (x : α) : ByteArray :=
  b.writeBytes a (Storable.encode x)

/-- The Base read: the value of type `α` at a `UInt64` byte offset. -/
def load (b : ByteArray) (α : Type) [Storable α] (a : UInt64) : α := b.read α a.toNat

/-- The Base write: `x` written at a `UInt64` byte offset. -/
def store {α : Type} [Storable α] (b : ByteArray) (a : UInt64) (x : α) : ByteArray :=
  b.write a.toNat x

/-- `n` zero bytes. -/
def zeros (n : ℕ) : ByteArray := ⟨Array.replicate n 0⟩

@[simp] theorem size_zeros (n : ℕ) : (zeros n).size = n := Array.size_replicate

@[simp] theorem size_writeBytes (b : ByteArray) (a : ℕ) {n : ℕ} (v : Vector UInt8 n) :
    (b.writeBytes a v).size = b.size := by
  unfold writeBytes; split
  · simp only [ByteArray.size, Array.size_ofFn]
  · rfl

/-- A write does not change the size. -/
@[simp] theorem size_write {α : Type} [Storable α] (b : ByteArray) (a : ℕ) (x : α) :
    (b.write a x).size = b.size := size_writeBytes ..

/-- A store does not change the size. -/
@[simp] theorem size_store {α : Type} [Storable α] (b : ByteArray) (a : UInt64) (x : α) :
    (b.store a x).size = b.size := size_writeBytes ..

/-- A byte after a write. -/
theorem byteAt_writeBytes (b : ByteArray) (a : ℕ) {n : ℕ} (v : Vector UInt8 n) (j : ℕ) :
    (b.writeBytes a v).byteAt j =
      if h : a + n ≤ b.size ∧ a ≤ j ∧ j < a + n then v[j - a] else b.byteAt j := by
  unfold writeBytes byteAt
  by_cases hfit : a + n ≤ b.size
  · by_cases hj : a ≤ j ∧ j < a + n
    · have hjs : j < b.size := by omega
      simp only [hfit, ↓reduceIte, hj, and_self, ↓reduceDIte]
      simp only [ByteArray.size, Array.size_ofFn] at *
      simp only [show j < b.data.size from hjs, ↓reduceDIte, ByteArray.getElem_eq_getElem_data,
        Array.getElem_ofFn, hj, and_self, ↓reduceDIte]
    · simp only [hfit, ↓reduceIte, hj, and_false, ↓reduceDIte]
      by_cases hjs : j < b.size
      · simp only [ByteArray.size, Array.size_ofFn] at *
        simp only [show j < b.data.size from hjs, ↓reduceDIte, ByteArray.getElem_eq_getElem_data,
          Array.getElem_ofFn, hj, ↓reduceDIte]
      · simp only [ByteArray.size, Array.size_ofFn] at *
        simp only [show ¬ j < b.data.size from hjs, ↓reduceDIte]
  · simp only [hfit, ↓reduceIte, false_and, ↓reduceDIte]

/-- Reading back the bytes just written. -/
theorem readBytes_writeBytes_same (b : ByteArray) (a : ℕ) {n : ℕ} (v : Vector UInt8 n)
    (h : a + n ≤ b.size) : (b.writeBytes a v).readBytes a n = v := by
  ext i hi
  simp only [readBytes, Vector.getElem_ofFn, byteAt_writeBytes]
  rw [dite_eq_left_of_eq_true (eq_true ⟨h, by omega, by omega⟩)]
  simp

/-- Reading bytes away from a write. -/
theorem readBytes_writeBytes_disjoint (b : ByteArray) (a a' : ℕ) {n n' : ℕ} (v : Vector UInt8 n)
    (h : a + n ≤ a' ∨ a' + n' ≤ a) : (b.writeBytes a v).readBytes a' n' = b.readBytes a' n' := by
  ext i hi
  simp only [readBytes, Vector.getElem_ofFn, byteAt_writeBytes]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

/-- A write that does not fit leaves the buffer unchanged. -/
theorem writeBytes_of_not_fit (b : ByteArray) (a : ℕ) {n : ℕ} (v : Vector UInt8 n)
    (h : ¬ a + n ≤ b.size) : b.writeBytes a v = b := by
  simp [writeBytes, h]

/-- Reading back the value just written. -/
theorem read_write_same {α : Type} [Storable α] (b : ByteArray) (a : ℕ) (x : α)
    (h : a + Storable.size α ≤ b.size) : (b.write a x).read α a = x := by
  simp only [read, write, readBytes_writeBytes_same _ _ _ h, Storable.decode_encode]

/-- Reading away from a write. -/
theorem read_write_disjoint {α β : Type} [Storable α] [Storable β] (b : ByteArray) (a a' : ℕ)
    (x : α) (h : a + Storable.size α ≤ a' ∨ a' + Storable.size β ≤ a) : (b.write a x).read β a' = b.read β a' := by
  simp only [read, write, readBytes_writeBytes_disjoint _ _ _ _ h]

/-- Two buffers of the same size with the same bytes are equal. -/
theorem ext_byteAt {b b' : ByteArray} (hs : b.size = b'.size) (h : ∀ j, b.byteAt j = b'.byteAt j) :
    b = b' := by
  cases b with | mk d => cases b' with | mk d' =>
  congr 1
  apply Array.ext hs
  intro i h1 h2
  have := h i
  simp only [byteAt, ByteArray.size, h1, h2, dite_true] at this
  exact this

/-- Writing back the bytes already there leaves the buffer unchanged. -/
theorem writeBytes_readBytes_self (b : ByteArray) (a n : ℕ) : b.writeBytes a (b.readBytes a n) = b := by
  by_cases hfit : a + n ≤ b.size
  · refine ext_byteAt (by simp) fun j => ?_
    rw [byteAt_writeBytes]
    split
    · simp only [readBytes, Vector.getElem_ofFn]; congr 1; omega
    · rfl
  · exact writeBytes_of_not_fit _ _ _ hfit

/-- A second write to the same bytes replaces the first. -/
theorem writeBytes_writeBytes_same (b : ByteArray) (a : ℕ) {n : ℕ} (v w : Vector UInt8 n) :
    (b.writeBytes a v).writeBytes a w = b.writeBytes a w := by
  refine ext_byteAt (by simp) fun j => ?_
  simp only [byteAt_writeBytes, size_writeBytes]
  by_cases h : a + n ≤ b.size ∧ a ≤ j ∧ j < a + n <;> simp [h]

/-- Writes to disjoint bytes commute. -/
theorem writeBytes_comm (b : ByteArray) (a a' : ℕ) {n n' : ℕ} (v : Vector UInt8 n) (w : Vector UInt8 n')
    (h : a + n ≤ a' ∨ a' + n' ≤ a) :
    (b.writeBytes a v).writeBytes a' w = (b.writeBytes a' w).writeBytes a v := by
  refine ext_byteAt (by simp) fun j => ?_
  simp only [byteAt_writeBytes, size_writeBytes]
  by_cases h1 : a + n ≤ b.size ∧ a ≤ j ∧ j < a + n <;>
    by_cases h2 : a' + n' ≤ b.size ∧ a' ≤ j ∧ j < a' + n' <;> simp [h1, h2]
  omega

/-- Writing back the value already there leaves the buffer unchanged. -/
theorem write_read_self {α : Type} [Storable α] (b : ByteArray) (a : ℕ) : b.write a (b.read α a) = b := by
  simp only [write, read, Storable.encode_decode, writeBytes_readBytes_self]

/-- A write that does not fit leaves the buffer unchanged. -/
theorem write_of_not_fit {α : Type} [Storable α] (b : ByteArray) (a : ℕ) (x : α)
    (h : ¬ a + Storable.size α ≤ b.size) : b.write a x = b :=
  writeBytes_of_not_fit _ _ _ h

end ByteArray

namespace Plato

/-- The eight bytes of a `UInt64`, least significant first. -/
def u64Bytes (u : UInt64) : Vector UInt8 8 :=
  #v[UInt8.ofNat u.toNat, UInt8.ofNat (u.toNat / 256), UInt8.ofNat (u.toNat / 65536),
    UInt8.ofNat (u.toNat / 16777216), UInt8.ofNat (u.toNat / 4294967296),
    UInt8.ofNat (u.toNat / 1099511627776), UInt8.ofNat (u.toNat / 281474976710656),
    UInt8.ofNat (u.toNat / 72057594037927936)]

/-- The `UInt64` of eight bytes, least significant first. -/
def u64OfBytes (v : Vector UInt8 8) : UInt64 :=
  UInt64.ofNat (v[0].toNat + 256 * v[1].toNat + 65536 * v[2].toNat + 16777216 * v[3].toNat +
    4294967296 * v[4].toNat + 1099511627776 * v[5].toNat + 281474976710656 * v[6].toNat +
    72057594037927936 * v[7].toNat)

theorem u64OfBytes_u64Bytes (u : UInt64) : u64OfBytes (u64Bytes u) = u := by
  apply UInt64.toNat_inj.mp
  have := u.toNat_lt
  simp only [u64OfBytes, u64Bytes, UInt64.toNat_ofNat', UInt8.toNat_ofNat', Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  omega

theorem u64Bytes_u64OfBytes (v : Vector UInt8 8) : u64Bytes (u64OfBytes v) = v := by
  have h0 := v[0].toNat_lt; have h1 := v[1].toNat_lt; have h2 := v[2].toNat_lt
  have h3 := v[3].toNat_lt; have h4 := v[4].toNat_lt; have h5 := v[5].toNat_lt
  have h6 := v[6].toNat_lt; have h7 := v[7].toNat_lt
  have hs : (u64OfBytes v).toNat = v[0].toNat + 256 * v[1].toNat + 65536 * v[2].toNat +
      16777216 * v[3].toNat + 4294967296 * v[4].toNat + 1099511627776 * v[5].toNat +
      281474976710656 * v[6].toNat + 72057594037927936 * v[7].toNat := by
    simp only [u64OfBytes, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [u64Bytes, hs, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, UInt8.toNat_ofNat']
    omega

/-- The four bytes of a `UInt32`, least significant first. -/
def u32Bytes (u : UInt32) : Vector UInt8 4 :=
  #v[UInt8.ofNat u.toNat, UInt8.ofNat (u.toNat / 256), UInt8.ofNat (u.toNat / 65536),
    UInt8.ofNat (u.toNat / 16777216)]

/-- The `UInt32` of four bytes, least significant first. -/
def u32OfBytes (v : Vector UInt8 4) : UInt32 :=
  UInt32.ofNat (v[0].toNat + 256 * v[1].toNat + 65536 * v[2].toNat + 16777216 * v[3].toNat)

/-- Decoding the bytes of a `UInt32` gives it back. -/
theorem u32OfBytes_u32Bytes (u : UInt32) : u32OfBytes (u32Bytes u) = u := by
  apply UInt32.toNat_inj.mp
  have := u.toNat_lt
  simp only [u32OfBytes, u32Bytes, UInt32.toNat_ofNat', UInt8.toNat_ofNat', Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  omega

/-- Four bytes are the bytes of their `UInt32`. -/
theorem u32Bytes_u32OfBytes (v : Vector UInt8 4) : u32Bytes (u32OfBytes v) = v := by
  have h0 := v[0].toNat_lt; have h1 := v[1].toNat_lt; have h2 := v[2].toNat_lt
  have h3 := v[3].toNat_lt
  have hs : (u32OfBytes v).toNat = v[0].toNat + 256 * v[1].toNat + 65536 * v[2].toNat +
      16777216 * v[3].toNat := by
    simp only [u32OfBytes, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [u32Bytes, hs, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, UInt8.toNat_ofNat']
    omega

/-- `UInt32`, stored little-endian. -/
instance : Storable UInt32 where
  size := 4
  encode := u32Bytes
  decode := u32OfBytes
  decode_encode := u32OfBytes_u32Bytes
  encode_decode := u32Bytes_u32OfBytes

/-- `F32`, stored as the little-endian bytes of its bits. -/
instance : Storable F32 where
  size := 4
  encode x := u32Bytes x.toUInt32
  decode v := F32.ofUInt32 (u32OfBytes v)
  decode_encode x := by simp only [u32OfBytes_u32Bytes]; rfl
  encode_decode v := u32Bytes_u32OfBytes v

@[simp] theorem size_u32 : Storable.size UInt32 = 4 := rfl

@[simp] theorem size_f32 : Storable.size F32 = 4 := rfl

/-- `UInt64`, stored little-endian. -/
instance : Storable UInt64 where
  size := 8
  encode := u64Bytes
  decode := u64OfBytes
  decode_encode := u64OfBytes_u64Bytes
  encode_decode := u64Bytes_u64OfBytes

/-- `F64`, stored as the little-endian bytes of its bits. -/
instance : Storable F64 where
  size := 8
  encode x := u64Bytes x.toUInt64
  decode v := F64.ofUInt64 (u64OfBytes v)
  decode_encode x := by simp only [u64OfBytes_u64Bytes]; rfl
  encode_decode v := u64Bytes_u64OfBytes v

@[simp] theorem size_u64 : Storable.size UInt64 = 8 := rfl

@[simp] theorem size_f64 : Storable.size F64 = 8 := rfl

/-- An array of `n` values of `α`, stored in a buffer of `n * size α` bytes; element `k` is at
byte `Storable.size α * k`. -/
def PackedArray (α : Type) [Storable α] (n : ℕ) := { b : ByteArray // b.size = Storable.size α * n }

/-- An array of `n` Float64 values. -/
abbrev F64Array (n : ℕ) := PackedArray F64 n

namespace PackedArray

variable {α : Type} [Storable α] {n : ℕ}

/-- Element `k`, or the value of zero bytes past the end. -/
def get (x : PackedArray α n) (k : ℕ) : α := x.1.read α (Storable.size α * k)

/-- The buffer's size. -/
@[simp] theorem size_val (x : PackedArray α n) : x.1.size = Storable.size α * n := x.2

/-- `x` with element `k` set to `y`; unchanged if `k` is past the end. -/
def set (x : PackedArray α n) (k : ℕ) (y : α) : PackedArray α n :=
  ⟨x.1.write (Storable.size α * k) y, by simp⟩

/-- Reading back the element just set. -/
theorem get_set_same (x : PackedArray α n) {k : ℕ} (y : α) (h : k < n) : (x.set k y).get k = y := by
  unfold get set
  apply ByteArray.read_write_same
  simp only [size_val]
  have := Nat.mul_le_mul_left (Storable.size α) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  exact this

/-- Setting an element leaves the others unchanged. -/
theorem get_set_ne (x : PackedArray α n) {k k' : ℕ} (y : α) (h : k' ≠ k) :
    (x.set k y).get k' = x.get k' := by
  unfold get set
  apply ByteArray.read_write_disjoint
  rcases Nat.lt_or_gt_of_ne h with h | h
  · right
    have := Nat.mul_le_mul_left (Storable.size α) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact this
  · left
    have := Nat.mul_le_mul_left (Storable.size α) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact this

/-- Setting an element to its value leaves the array unchanged. -/
theorem set_get_self (x : PackedArray α n) (k : ℕ) : x.set k (x.get k) = x :=
  Subtype.ext (ByteArray.write_read_self _ _)

/-- A second set of the same element replaces the first. -/
theorem set_set_same (x : PackedArray α n) (k : ℕ) (y z : α) : (x.set k y).set k z = x.set k z :=
  Subtype.ext (ByteArray.writeBytes_writeBytes_same _ _ _ _)

/-- Sets of different elements commute. -/
theorem set_set_comm (x : PackedArray α n) {k k' : ℕ} (y z : α) (h : k ≠ k') :
    (x.set k y).set k' z = (x.set k' z).set k y := by
  apply Subtype.ext
  apply ByteArray.writeBytes_comm
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    have := Nat.mul_le_mul_left (Storable.size α) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact this
  · right
    have := Nat.mul_le_mul_left (Storable.size α) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact this

/-- Arrays with the same elements are equal. -/
theorem ext {x y : PackedArray α n} (h : ∀ k < n, x.get k = y.get k) : x = y := by
  apply Subtype.ext
  apply ByteArray.ext_byteAt (by simp)
  intro j
  by_cases hj : j < Storable.size α * n
  · have hs : 0 < Storable.size α := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
    have hk : j / Storable.size α < n := (Nat.div_lt_iff_lt_mul hs).2 (by rwa [mul_comm])
    have h1 := congrArg Storable.encode (h _ hk)
    unfold get ByteArray.read at h1
    rw [Storable.encode_decode, Storable.encode_decode] at h1
    have h2 := congrArg (fun v => v[j % Storable.size α]'(Nat.mod_lt _ hs)) h1
    simp only [ByteArray.readBytes, Vector.getElem_ofFn] at h2
    rwa [Nat.div_add_mod] at h2
  · simp [ByteArray.byteAt, x.2, y.2, hj]

/-- The array of zero bytes. -/
def zero (α : Type) [Storable α] (n : ℕ) : PackedArray α n := ⟨ByteArray.zeros (Storable.size α * n), by simp⟩

/-- The bytes `b` as an array of `n` values, if there are exactly `n * size α` of them. -/
def ofBytes? (n : ℕ) (b : ByteArray) : Option (PackedArray α n) :=
  if h : b.size = Storable.size α * n then some ⟨b, h⟩ else none

/-- The bytes `b` as an array of `n` values; the zero array if `b` has the wrong size. Total, so
a compiled function's result needs no proof inside its term. -/
def ofBuf (n : ℕ) (b : ByteArray) : PackedArray α n :=
  if h : b.size = Storable.size α * n then ⟨b, h⟩ else zero α n

/-- Every element of the zero array is the value of zero bytes. -/
theorem get_zero (k : ℕ) : (zero α n).get k = Storable.decode (Vector.replicate (Storable.size α) 0) := by
  unfold get zero ByteArray.read
  congr 1
  ext i hi
  simp only [ByteArray.readBytes, ByteArray.byteAt, Vector.getElem_ofFn, Vector.getElem_replicate]
  split
  · simp [ByteArray.zeros, ByteArray.getElem_eq_getElem_data]
  · rfl

/-- Past the end, an element is the value of zero bytes. -/
theorem get_of_ge (x : PackedArray α n) {k : ℕ} (h : n ≤ k) :
    x.get k = Storable.decode (Vector.replicate (Storable.size α) 0) := by
  unfold get ByteArray.read
  congr 1
  ext i hi
  simp only [ByteArray.readBytes, ByteArray.byteAt, Vector.getElem_ofFn, Vector.getElem_replicate]
  have hs := x.2
  have := Nat.mul_le_mul_left (Storable.size α) h
  rw [dif_neg (by omega)]

/-- A buffer of the right size is read back unchanged. -/
theorem ofBuf_val (x : PackedArray α n) : ofBuf n x.1 = x := by
  unfold ofBuf; exact dite_eq_left_of_eq_true (eq_true x.2) |>.trans rfl

section Reals

variable {e m : ℕ} [Storable (Flt e m)]

/-- The real values of an array of floats, as a function of the index: the view of a flat real
state. 0 past the end. -/
noncomputable def toReals (x : PackedArray (Flt e m) n) : ℕ → ℝ := fun k => (x.get k).toReal

theorem toReals_apply (x : PackedArray (Flt e m) n) (k : ℕ) : x.toReals k = (x.get k).toReal := rfl

/-- Updating the real values at `k < n` with a float's value is setting element `k`. -/
theorem update_toReals (x : PackedArray (Flt e m) n) {k : ℕ} (y : Flt e m) (h : k < n) :
    Function.update x.toReals k y.toReal = (x.set k y).toReals := by
  ext k'
  by_cases hk : k' = k
  · subst hk; simp [toReals, get_set_same _ _ h]
  · simp [toReals, Function.update_apply, hk, get_set_ne _ _ hk]

end Reals

/-- The zero array of Float64 values reads as the zero function. -/
theorem toReals_zero (n : ℕ) : (zero F64 n).toReals = 0 := by
  ext k
  rw [toReals_apply, get_zero]
  exact Flt.toReal_zero false

/-- An array of floats reads as 0 past its end. -/
theorem toReals_of_ge (x : PackedArray F64 n) {k : ℕ} (h : n ≤ k) : x.toReals k = 0 := by
  rw [toReals_apply, get_of_ge x h, ← get_zero (n := n) k]
  exact (congrFun (toReals_zero n) k : _)

end PackedArray

end Plato
