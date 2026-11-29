import Mathlib

/-! # Controlling repeated forbidden neighbours by pairwise intersections -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

theorem union_overlap (I : Finset ι) (B : ι → Finset α) :
    ∑ i∈I,(B i).card ≤ (I.biUnion B).card+∑ i∈I,∑ w∈I.erase i,(B i∩B w).card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I ni ih =>
    have sub : B i∩I.biUnion B ⊆ I.biUnion (fun w => B i∩B w) := by
      intro x hx
      obtain ⟨hi,rest⟩ := mem_inter.mp hx
      obtain ⟨w,hw,hxw⟩ := mem_biUnion.mp rest
      exact mem_biUnion.mpr ⟨w,hw,mem_inter.mpr ⟨hi,hxw⟩⟩
    have cross := (card_le_card sub).trans (card_biUnion_le ..)
    have rem := card_union_add_card_inter (B i) (I.biUnion B)
    have grow : ∑ u∈I,∑ w∈I.erase u,(B u∩B w).card ≤
        ∑ u∈I,∑ w∈(insert i I).erase u,(B u∩B w).card := by
      apply sum_le_sum
      intro u _
      exact sum_le_sum_of_subset (erase_subset_erase u (subset_insert i I))
    rw [sum_insert ni,sum_insert ni,biUnion_insert,erase_insert ni]
    omega

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.union_overlap
