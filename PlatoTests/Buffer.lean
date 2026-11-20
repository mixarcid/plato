import Plato.Buffer

/-! Tests for buffers: little-endian byte order, reading back a write, and total accesses. -/

open Plato

#guard ((ByteArray.zeros 16).write 8 (0x0102030405060708 : UInt64)).read UInt64 8 == 0x0102030405060708
#guard ((ByteArray.zeros 16).write 8 (0x0102030405060708 : UInt64)).byteAt 8 == 8
#guard ((ByteArray.zeros 16).write 8 (0x0102030405060708 : UInt64)).byteAt 15 == 1
-- A write that does not fit changes nothing; a read past the end gives zero bytes.
#guard ((ByteArray.zeros 12).write 8 (7 : UInt64)).read UInt64 8 == 0

example (b : ByteArray) (x : F64) (h : 8 + 8 ≤ b.size) : (b.write 8 x).read F64 8 = x :=
  b.read_write_same 8 x h

example (b : ByteArray) (x : F64) : (b.write 0 x).read F64 8 = b.read F64 8 :=
  b.read_write_disjoint 0 8 x (by simp)
