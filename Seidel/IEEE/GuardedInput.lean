import Seidel.IEEE.Keys
import Seidel.DivisionFree.Radix

namespace Seidel.IEEE.Binary64

open private canonicalBits from Seidel.IEEE.Keys

private abbrev Key := UInt64 × UInt64

private def canonicalWord (b : UInt64) : UInt64 :=
  if b = 0x8000000000000000 then 0 else b

private def wordKey (p : RawPoint) : Key := (canonicalWord p.x, canonicalWord p.y)

private def wordBit (w : UInt64) (i : Nat) : Bool :=
  (w >>> i.toUInt64) &&& 1 != 0

private def keyBit (w : Key) (i : Nat) : Bool :=
  if i < 64 then wordBit w.2 i else wordBit w.1 (i - 64)

private def uniqueKeys : Nat → List Key → Bool
  | _, [] | _, [_] => true
  | _, [a, b] => a != b
  | 0, _ => false
  | width + 1, keys =>
    let buckets := keys.partition (keyBit · width)
    uniqueKeys width buckets.1 && uniqueKeys width buckets.2

/-- Check duplicate geometric coordinates using two machine words per key
and at most 128 classifications per vertex. Signed zeros share a key. -/
def distinctWords (points : Array RawPoint) : Bool :=
  uniqueKeys 128 (points.toList.map wordKey)

/-- Finiteness and distinctness for the fixed-width polygon path. The
original boundary array is unchanged by the key partitions. -/
def validGuardedInput (points : Array (Point Float)) : Bool :=
  3 ≤ points.size && points.all (fun p => p.x.isFinite && p.y.isFinite) &&
    distinctWords (points.map floatBits)

private noncomputable def encode (p : Key) : Nat := 2 ^ 64 * p.1.toNat + p.2.toNat

private theorem encode_injective : Function.Injective encode := by
  rintro ⟨a, b⟩ ⟨c, d⟩ eq
  have hb := b.toNat_lt_size
  have hd := d.toNat_lt_size
  change b.toNat < 2 ^ 64 at hb
  change d.toNat < 2 ^ 64 at hd
  change 2 ^ 64 * a.toNat + b.toNat = 2 ^ 64 * c.toNat + d.toNat at eq
  have ac : a = c := UInt64.toNat_inj.mp (by omega)
  have bd : b = d := UInt64.toNat_inj.mp (by omega)
  rw [ac, bd]

private theorem wordBit_eq (w : UInt64) {i : Nat} (fits : i < 64) :
    wordBit w i = w.toNat.testBit i := by
  have small : i < UInt64.size := by change i < 2 ^ 64; omega
  have amount : i.toUInt64.toNat % 64 = i := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fits]
  apply Bool.eq_iff_iff.mpr
  simp only [wordBit, bne_iff_ne, Nat.testBit]
  have words : ((w >>> i.toUInt64) &&& 1) ≠ 0 ↔
      ((w >>> i.toUInt64) &&& 1).toNat ≠ (0 : UInt64).toNat :=
    not_congr UInt64.toNat_inj.symm
  rw [words, UInt64.toNat_and, UInt64.toNat_shiftRight, amount]
  simp [Nat.and_comm]

private theorem keyBit_eq (w : Key) {i : Nat} (fits : i < 128) :
    keyBit w i = (encode w).testBit i := by
  have low : w.2.toNat < 2 ^ 64 := w.2.toNat_lt_size
  have packed : encode w = (w.1.toNat <<< 64) ||| w.2.toNat := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, encode, Nat.mul_comm w.1.toNat]
  rw [packed, Nat.testBit_or, Nat.testBit_shiftLeft, keyBit]
  split
  · rename_i lt
    simp [wordBit_eq _ lt, show ¬ (64 ≤ i) by omega]
  · rename_i le
    have clear : w.2.toNat.testBit i = false := Nat.testBit_eq_false_of_lt
      (low.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [wordBit_eq _ (show i - 64 < 64 by omega), show 64 ≤ i by omega, clear]

private theorem keyDifferent (a b : Key) : (a != b) = (encode a != encode b) :=
  Bool.eq_iff_iff.mpr (by
    simp only [bne_iff_ne]
    exact not_congr encode_injective.eq_iff.symm)

private theorem uniqueKeys_eq (width : Nat) (bounded : width ≤ 128) (keys : List Key) :
    uniqueKeys width keys = DivisionFree.radixNodup width (keys.map encode) := by
  induction width generalizing keys with
  | zero => rcases keys with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      simp [uniqueKeys, DivisionFree.radixNodup, keyDifferent]
  | succ k ih =>
    rcases keys with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · rfl
    · rfl
    · simp [uniqueKeys, DivisionFree.radixNodup, keyDifferent]
    · let keys := a :: b :: c :: rest
      have partitions : (keys.partition (keyBit · k)).1.map encode =
            ((keys.map encode).partition (·.testBit k)).1 ∧
          (keys.partition (keyBit · k)).2.map encode =
            ((keys.map encode).partition (·.testBit k)).2 := by
        simp [List.partition_eq_filter_filter, List.filter_map, Function.comp_def,
          keyBit_eq _ (show k < 128 by omega)]
      change (uniqueKeys k (keys.partition (keyBit · k)).1 &&
        uniqueKeys k (keys.partition (keyBit · k)).2) = _
      rw [ih (by omega), ih (by omega), partitions.1, partitions.2]
      rfl

private theorem canonicalWord_eq (w : UInt64) : (canonicalWord w).toNat = canonicalBits w := by
  unfold canonicalWord canonicalBits
  by_cases eq : w = 0x8000000000000000
  · subst w; rfl
  · have ne : w.toNat ≠ 2 ^ 63 := by
      intro same
      exact eq (UInt64.toNat_inj.mp same)
    rw [ite_eq_right eq, ite_eq_right ne]

private theorem encode_wordKey (p : RawPoint) : encode (wordKey p) = pointKey p := by
  simp [encode, wordKey, pointKey, canonicalWord_eq]

theorem distinctWords_eq (points : Array RawPoint) :
    distinctWords points = DivisionFree.radixNodup 128 (points.toList.map pointKey) := by
  rw [distinctWords, uniqueKeys_eq 128 (by decide)]
  simp [List.map_map, Function.comp_def, encode_wordKey]

theorem distinctWords_sound (points : Array RawPoint) :
    distinctWords points = true ↔ (points.toList.map pointKey).Nodup := by
  rw [distinctWords_eq, DivisionFree.radixNodup_iff]
  intro key hk
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hk
  exact pointKey_lt p

#guard validGuardedInput #[⟨0, -0.0⟩, ⟨1, 0⟩, ⟨0, 1⟩]
#guard !validGuardedInput #[⟨0, -0.0⟩, ⟨1, 0⟩, ⟨0, 0⟩]

end Seidel.IEEE.Binary64
