import Erdos722ExactPathClassCount
import Erdos722BinaryHyperplaneNumber

/-! # Multiplicities of translations of each affine dimension -/
namespace Erdos722.PathTransport
open Finset FourPoint BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def shiftWeight (n r : ℕ) := flatNumber n r*3^(n-2^r)

theorem shift_weight_bound (d : ℕ) :
    3^(2^d)+∑ r∈range (d+1), shiftWeight (2^d) r≤4^(2^d) := by
  let g (m : ℕ) := 3^(2^d-m)
  have sum := sum_by_dimension d g
  change _=g 0+∑ r∈range (d+1),shiftWeight (2^d) r at sum
  rw [show g 0=3^(2^d) by simp [g]] at sum
  rw [←sum]
  calc
    _≤∑ C : Finset (Cube d), Nat.card {t : Cube d → Fibre // zeroSites t=C} := by
      apply sum_le_sum
      intro C _
      rw [zero_set_count]
      by_cases h : Closed C
      · rw [if_pos h]
      · rw [if_neg h];exact Nat.zero_le _
    _=∑ C : Finset (Cube d), ∑ _t : {t : Cube d → Fibre // zeroSites t=C}, (1:ℕ) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.card_eq_fintype_card]
    _=∑ _t : Cube d → Fibre, (1:ℕ) := Fintype.sum_fiberwise' zeroSites (fun _ => 1)
    _=_ := by simp [Cube,Fibre]

theorem exists_flat_of_rank {d r : ℕ} (room : r≤d) :
    ∃ C : Finset (Cube d), Closed C ∧ C.card=2^r := by
  let U := (univ : Finset (Cube d))
  have cap : 2^r≤U.card := by
    simpa only [U,card_univ,Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin]
      using (Nat.pow_le_pow_right (by decide : 0<2) room)
  obtain ⟨l,h⟩ := (card_pos.mp (show 0<(frames U r).card by
    rw [frame_count (whole_closed d)]
    exact frameNumber_pos cap))
  exact ⟨hull l,(frame_properties (whole_closed d) h).1,(frame_properties (whole_closed d) h).2.2⟩

theorem top_flat_number (d : ℕ) : flatNumber (2^d) d=1 :=
  Nat.div_self (frameNumber_pos (le_refl (2^d)))

theorem identity_mass (d : ℕ) : fixedMass (2^d) (2^d)=55296^(QuadSwitch.blockNumber (2^d)) := by
  let U := (univ : Finset (Cube d))
  have size : U.card=2^d := by simp [U,Cube]
  have eq : flatProduct U=fixedMass (2^d) U.card := flat_mass (whole_closed d)
  rw [size] at eq
  rw [←eq]
  change (∏ B : (cubeRule d).blocks, FourSymbolTranslations.fixedAtWeight (B.val\U).card)=_
  have gone (B : (cubeRule d).blocks) : B.val\U=∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
  simp only [gone,card_empty,FourSymbolTranslations.fixedAtWeight,prod_const,card_univ,Fintype.card_coe]
  rw [QuadSwitch.base_block_count (cubeRule d).isBlockDesign]
  simp [Cube,QuadSwitch.blockNumber]

#print axioms shiftWeight
#print axioms shift_weight_bound
#print axioms exists_flat_of_rank
#print axioms top_flat_number
#print axioms identity_mass
end
end Erdos722.PathTransport
