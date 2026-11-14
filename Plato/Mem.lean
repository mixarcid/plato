import Plato.Float

/-!
The memory of Base: one byte array, read little-endian. Reads are total (0 past the end); the
lowering theorem proves the reads of a compiled function in bounds. Also `F64Array n`, the
user-facing array of Float64 values, and the lemmas that say where an element lands when arrays
are concatenated into the buffer. See "Memory model and data layout" in `docs/SPEC.md`.
-/

namespace Plato

/-- The memory buffer. -/
abbrev Mem := ByteArray

namespace Mem

/-- The byte at address `a` as a `UInt64`, or 0 past the end. -/
def byte (m : Mem) (a : ℕ) : UInt64 := if h : a < m.size then m[a].toUInt64 else 0

/-- The eight bytes at `a`, little-endian. -/
def readU64 (m : Mem) (a : ℕ) : UInt64 :=
  m.byte a ||| m.byte (a + 1) <<< 8 ||| m.byte (a + 2) <<< 16 ||| m.byte (a + 3) <<< 24 |||
    m.byte (a + 4) <<< 32 ||| m.byte (a + 5) <<< 40 ||| m.byte (a + 6) <<< 48 |||
    m.byte (a + 7) <<< 56

/-- The Float64 whose bits are the eight bytes at `a`. -/
def readF64 (m : Mem) (a : ℕ) : F64 := F64.ofUInt64 (m.readU64 a)

/-- The Base read: the Float64 at a `UInt64` address. -/
def loadF64 (m : Mem) (a : UInt64) : F64 := m.readF64 a.toNat

/-- A byte inside the first part of a concatenation is a byte of the first part. -/
theorem byte_append_left {m₁ m₂ : Mem} {a : ℕ} (h : a < m₁.size) : (m₁ ++ m₂).byte a = m₁.byte a := by
  have h' : a < (m₁ ++ m₂).size := by rw [ByteArray.size_append]; omega
  simp only [byte, h, h', ↓reduceDIte, ByteArray.getElem_append_left h]

/-- A byte past the first part of a concatenation is a byte of the second part. -/
theorem byte_append_right (m₁ m₂ : Mem) (a : ℕ) : (m₁ ++ m₂).byte (m₁.size + a) = m₂.byte a := by
  unfold byte
  by_cases h : a < m₂.size
  · have h' : m₁.size + a < (m₁ ++ m₂).size := by rw [ByteArray.size_append]; omega
    simp only [h, h', ↓reduceDIte, ByteArray.getElem_append_right (show m₁.size ≤ m₁.size + a by omega),
      Nat.add_sub_cancel_left]
  · have h' : ¬ m₁.size + a < (m₁ ++ m₂).size := by rw [ByteArray.size_append]; omega
    simp only [h, h', ↓reduceDIte]

/-- A read inside the first part of a concatenation reads the first part. -/
theorem readF64_append_left {m₁ m₂ : Mem} {a : ℕ} (h : a + 8 ≤ m₁.size) :
    (m₁ ++ m₂).readF64 a = m₁.readF64 a := by
  simp only [readF64, readU64, byte_append_left (m₂ := m₂) (show a < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 1 < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 2 < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 3 < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 4 < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 5 < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 6 < m₁.size by omega),
    byte_append_left (m₂ := m₂) (show a + 7 < m₁.size by omega)]

/-- A read past the first part of a concatenation reads the second part. -/
theorem readF64_append_right (m₁ m₂ : Mem) (a : ℕ) :
    (m₁ ++ m₂).readF64 (m₁.size + a) = m₂.readF64 a := by
  simp only [readF64, readU64, Nat.add_assoc, byte_append_right]

/-- Concatenates the byte arrays `l` into one buffer, first to last. -/
def pack (l : List Mem) : Mem := l.foldl (· ++ ·) ByteArray.empty

/-- Appending more parts after `m` does not change a read inside `m`. -/
theorem readF64_foldl_append (l : List Mem) {m : Mem} {a : ℕ} (h : a + 8 ≤ m.size) :
    (l.foldl (· ++ ·) m).readF64 a = m.readF64 a := by
  induction l generalizing m with
  | nil => rfl
  | cons y l ih =>
    simp only [List.foldl_cons]
    rw [ih (by rw [ByteArray.size_append]; omega), readF64_append_left h]

end Mem

/-- An array of `n` Float64 values, stored as `8 * n` bytes, little-endian. -/
def F64Array (n : ℕ) := { b : ByteArray // b.size = 8 * n }

namespace F64Array

/-- Element `k`, or 0 past the end. -/
def get {n : ℕ} (x : F64Array n) (k : ℕ) : F64 := Mem.readF64 x.1 (8 * k)

/-- The bytes `b` as an array of `n` values, if there are exactly `8 * n` of them. -/
def ofBytes? (n : ℕ) (b : ByteArray) : Option (F64Array n) :=
  if h : b.size = 8 * n then some ⟨b, h⟩ else none

end F64Array

end Plato
