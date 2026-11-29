import Erdos722NineLocalPlaneTests
import Erdos722PlaneAnnihilatorMasks

/-! # Canonical representatives for local plane kernels -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions

theorem allowed_iff (a b : CharCode) : allowed a.val b.val≠0 ↔ LocalCut (matrix a b) := by
  rw [modes_iff]
  constructor
  · intro nz
    by_contra! none
    apply nz
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases lt : k<9
    · have fail := (allowed_bit a b ⟨k,lt⟩).not.mpr (fun h => by obtain ⟨j,bad⟩ := none ⟨k,lt⟩;exact bad (h j))
      simpa only [Nat.zero_testBit,Bool.not_eq_true] using fail
    · have bound : allowed a.val b.val<512 := (by decide +kernel : ∀ i j : CharCode,allowed i.val j.val<512) a b
      have pow : 512≤2^k := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤k))
      simpa only [Nat.zero_testBit] using Nat.testBit_lt_two_pow (bound.trans_le pow)
  · rintro ⟨k,ok⟩ zero
    have one := (allowed_bit a b k).mpr ok
    simp [zero] at one

/-- XOR of character masks represents the sum of their characters. -/
def third (a b : CharCode) : CharCode := ⟨a.val ^^^ b.val,
  Nat.xor_lt_two_pow (n:=6) a.isLt b.isLt⟩

theorem third_word : ∀ a b : CharCode,unpack (third a b)=unpack a+unpack b := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 4000000 in
  decide +kernel

def ordered (a b : CharCode) := 0<a.val ∧ a.val<b.val ∧ b.val<(third a b).val
instance (a b : CharCode) : Decidable (ordered a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def localPlanes := (univ : Finset (CharCode×CharCode)).filter fun c => ordered c.1 c.2
def localRealized := localPlanes.filter fun c => allowed c.1 c.2≠0

theorem local_census : localPlanes.card=651 ∧ localRealized.card=208 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel

#print axioms allowed_iff
#print axioms third_word
#print axioms local_census
end Erdos722.PlaneSpectrum
