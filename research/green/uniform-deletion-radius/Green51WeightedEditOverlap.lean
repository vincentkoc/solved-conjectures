import Green51SubsamplePairEnergy
import Green51BatchSumsetChanges

/-! # Accounting for actual representation counts when a batch is added -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51BalancedOmissions Green51RootedSumsetInfluence
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem weight_mono {n : ℕ} {A P : Finset (Cube n)} (inc : A⊆P) (d : Cube n) :
    weight A d ≤ weight P d := by
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨inc a,inc b⟩

theorem interaction_mono {n : ℕ} {A B U S : Finset (Cube n)} (ab : A⊆B) (us : U⊆S) :
    interaction A U ≤ interaction B S := by
  unfold interaction
  exact (sum_le_sum fun p _ => weight_mono ab (p.1+p.2)).trans
    (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_offDiag.mpr ⟨us (mem_offDiag.mp hp).1,
       us (mem_offDiag.mp hp).2.1,(mem_offDiag.mp hp).2.2⟩) (by intros;omega))

theorem intersection_identity {n : ℕ} (A : Finset (Cube n)) (x z : Cube n) :
    (Green51BalancedOmissions.translate x A∩Green51BalancedOmissions.translate z A).card=weight A (x+z) := by
  have eq : Green51BalancedOmissions.translate x
      (Green51BalancedOmissions.translate x A∩Green51BalancedOmissions.translate z A)=representatives A (x+z) := by
    ext y
    simp only [mem_translate,mem_inter,mem_filter,representatives,add_assoc,ZModModule.add_self,add_zero]
    rw [add_comm y (x+z),add_assoc]
  rw [weight,←eq,translate_card]

theorem inserted_overlap {n : ℕ} (A : Finset (Cube n)) (x z : Cube n) :
    (new_values A x∩new_values A z).card≤weight A (x+z) := by
  rw [←intersection_identity]
  exact card_le_card (inter_subset_inter sdiff_subset sdiff_subset)

theorem weighted_batch {n : ℕ} (A U : Finset (Cube n)) (dis : Disjoint U A) :
    (A+A).card+(∑ x∈U,influence A x) ≤ ((A∪U)+(A∪U)).card+interaction A U ∧
    ((A∪U)+(A∪U)).card ≤ (A+A).card+(∑ x∈U,influence A x)+U.card^2 := by
  have cap : row_cap A A.card := fun _ _ => card_le_card (filter_subset ..)
  refine ⟨?_,(batch_gain A U dis cap).2⟩
  obtain ⟨incl,_,separate⟩ := gain_shape A U
  have low := card_le_card incl
  rw [card_union_of_disjoint separate] at low
  have p := union_overlap U (new_values A)
  have val : ∀ x∈U,(new_values A x).card=influence A x :=
    fun _ hx => new_value_count (disjoint_left.mp dis hx)
  rw [sum_congr rfl val] at p
  have cost : (∑ x∈U,∑ z∈U.erase x,(new_values A x∩new_values A z).card) ≤ interaction A U := by
    rw [interaction,ordered_sum U (fun x z => weight A (x+z))]
    exact sum_le_sum fun x _ => sum_le_sum fun z _ => inserted_overlap A x z
  change (∑ x∈U,influence A x) ≤ _ at p
  omega

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.weight_mono
#print axioms Green51HereditaryEditRadius.interaction_mono
#print axioms Green51HereditaryEditRadius.intersection_identity
#print axioms Green51HereditaryEditRadius.inserted_overlap
#print axioms Green51HereditaryEditRadius.weighted_batch
