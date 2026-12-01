import Erdos478SharpSignCeilings
import Erdos478ConditionalFixedHits

/-! The sharp, attained endpoint ceiling for each sign coset. -/
namespace Erdos478.ParityResolved
open Equiv Finset FrobeniusCounts ConditionalGaps LowGapAction
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {k : I → ℕ}

theorem parityMean_mono (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ)
    (u v : ((i : I) → Perm (Fin (k i))) → ℝ) (h : ∀ g,u g≤v g) :
    parityMean W z u≤parityMean W z v :=
  uniform_mono (fun _ ↦ uniform_mono (fun _ ↦ h _))

theorem ceiling_attained (two : ∀ i,2≤k i) (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) :
    0<parityMean W z (fun π : (i : I) → Perm (Fin (k i)) ↦
      if (∑ i,pointCount (π i))+2*minOdd W z=∑ i,k i then 1 else 0) := by
  obtain ⟨t,ht⟩ := (minOdd_spec W z).1
  have mass := extreme_mass k two W z t.val
  rw [if_pos t.prop] at mass
  have den : 0<(Fintype.card W:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pos := div_pos (prod_pos (s:=(univ : Finset I)) fun i _ ↦ extreme_weight_pos (k i) (two i) (t.val i)) den
  rw [←mass] at pos
  refine pos.trans_le (parityMean_mono W z _ _ ?_)
  intro π
  by_cases eq : ∀ i,pointCount (π i)=extremeCount (k i) (t.val i)
  · have sum := extreme_sum k two t.val
    rw [ht] at sum
    have goalEq : (∑ i,pointCount (π i))+2*minOdd W z=∑ i,k i := by simpa only [eq] using sum
    rw [if_pos eq,if_pos goalEq]
  · rw [if_neg eq]
    split <;> norm_num

theorem minOdd_le_card (W : Subgroup (I → ℤˣ)) (z : I → ℤˣ) : minOdd W z≤Fintype.card I :=
  ((minOdd_spec W z).2 ⟨z,by simp⟩).trans (card_le_univ _)

#print axioms parityMean_mono
#print axioms ceiling_attained
#print axioms minOdd_le_card
end
end Erdos478.ParityResolved
