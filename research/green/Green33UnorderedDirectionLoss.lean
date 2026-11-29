import Green33AffineSecantDirections

/-! Exact pair budget for deleting outliers from a direction set. -/

open Finset
open scoped Classical

namespace Green33AffineSecants

variable {F : Type*} [Field F]

private noncomputable def pairDirection (T : Finset (F×F)) : Option F :=
  if h : ∃ m, ∀ a∈T, ∀ b∈T,a≠b → slope a b=m then h.choose else none

private theorem direction_pair {a b : F×F} (ne : a≠b) :
    pairDirection {a,b}=slope a b := by
  classical
  have h : ∃ m, ∀ x∈({a,b} : Finset (F×F)), ∀ y∈({a,b} : Finset (F×F)),x≠y → slope x y=m := by
    refine ⟨slope a b,?_⟩
    intro x hx y hy n
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact (n rfl).elim | exact slope_swap _ _
  rw [pairDirection,dif_pos h]
  exact (h.choose_spec a (by simp) b (by simp) ne).symm

/-- Deleting k−t points from a k-point set removes at most choose(k,2)−choose(t,2)
directions. Diagonal pairs contribute zero. -/
theorem unordered_deletion [Fintype F] {P S : Finset (F×F)} (sub : S⊆P) :
    (directions S)ᶜ.card ≤ (directions P)ᶜ.card+(P.card.choose 2-S.card.choose 2) := by
  classical
  let E := P.powersetCard 2 \ S.powersetCard 2
  have cov : (directions S)ᶜ ⊆ (directions P)ᶜ ∪ E.image pairDirection := by
    intro m hm
    by_cases no : m∉directions P
    · exact mem_union_left _ (mem_compl.mpr no)
    obtain ⟨a,ha,b,hb,ne,rfl⟩ := mem_directions.mp (not_not.mp no)
    have big : {a,b} ∈ P.powersetCard 2 := mem_powersetCard.mpr
      ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [ne]⟩
    have small : {a,b} ∉ S.powersetCard 2 := by
      intro sm
      have h := (mem_powersetCard.mp sm).1
      exact (mem_compl.mp hm) (mem_directions.mpr ⟨a,h (by simp),b,h (by simp),ne,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨{a,b},mem_sdiff.mpr ⟨big,small⟩,direction_pair ne⟩)
  have sz : E.card=P.card.choose 2-S.card.choose 2 := by
    rw [show E=P.powersetCard 2 \ S.powersetCard 2 from rfl,card_sdiff_of_subset (powersetCard_mono sub)]
    simp
  exact (card_le_card cov).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans_eq sz) _))

end Green33AffineSecants

#print axioms Green33AffineSecants.unordered_deletion
