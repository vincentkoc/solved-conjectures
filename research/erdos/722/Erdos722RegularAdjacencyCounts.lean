import Erdos722TranslationIntersectionClasses

/-! Every positive intersection with a fixed-point-free translate uses one directed adjacency. -/
namespace Erdos722.HigherRegularPacking
open Finset Equiv GlobalOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem overlap_class_positive_bound (τ : Perm X) (free : ∀ x,τ x≠x) {k j : ℕ} (two : 2≤k) (pos : 0<j) :
    (overlapClass τ k j).card≤Fintype.card X*(Fintype.card X-2).choose (k-2) := by
  let P := fun x : X => ({x,τ x} : Finset X)
  have size (x) : (P x).card=2 := by simp [P,(free x).symm]
  let S := fun x => sphere (univ : Finset X) (P x) k 2
  have room (x) : (S x).card=(Fintype.card X-2).choose (k-2) := by
    simp only [S,sphere_card (subset_univ _) two,card_univ,size,Nat.choose_self,one_mul]
  have cover : overlapClass τ k j⊆univ.biUnion S := by
    intro U hu
    obtain ⟨uk,meet⟩ := mem_filter.mp hu
    obtain ⟨a,ha⟩ := card_pos.mp (meet ▸ pos)
    obtain ⟨im,ina⟩ := mem_inter.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp im
    have sub : P x⊆U := insert_subset hx (singleton_subset_iff.mpr ina)
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨uk,by rw [inter_eq_right.mpr sub,size]⟩⟩
  calc
    _≤(univ.biUnion S).card := card_le_card cover
    _≤∑ x : X,(S x).card := card_biUnion_le
    _=_ := by simp [room]

#print axioms overlap_class_positive_bound
end
end Erdos722.HigherRegularPacking
