import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Disjoint translates for a short description of a set with small iterated sumsets

The maximal-disjoint-family argument is Ruzsa's covering lemma. We keep the
disjoint family as well as its cover, so a large family can feed the next step.
-/

open Finset
open scoped Classical Pointwise

namespace Green39IteratedTranslatePacking

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem pack (S R : Finset G) (ne : R.Nonempty) :
    ∃ F ⊆ S, (F : Set G).PairwiseDisjoint (· +ᵥ R) ∧ S ⊆ F+(R-R) := by
  classical
  let C := S.powerset.filter fun (F : Finset G) => (F : Set G).PairwiseDisjoint (· +ᵥ R)
  obtain ⟨F,mx⟩ := C.exists_maximal (filter_nonempty_iff.mpr
    ⟨∅,empty_mem_powerset _,by simp⟩)
  simp only [C,mem_filter,mem_powerset] at mx
  obtain ⟨sub,dis⟩ := mx.1
  refine ⟨F,sub,dis,fun x hx => ?_⟩
  by_cases inF : x ∈ F
  · exact subset_add_left _ ne.zero_mem_sub inF
  by_cases! all : ∀ y ∈ F,Disjoint (x +ᵥ R) (y +ᵥ R)
  · refine (mx.not_gt ?_ (ssubset_insert inF)).elim
    rw [insert_subset_iff,coe_insert]
    exact ⟨⟨hx,sub⟩,dis.insert fun _ hy _ => all _ hy⟩
  simp_rw [not_disjoint_iff, ← neg_vadd_mem_iff] at all
  obtain ⟨y,hy,z,hx,hy'⟩ := all
  exact mem_add.mpr ⟨y,hy,-y+x,mem_sub.mpr ⟨_,hy',_,hx,by simp⟩,by simp⟩

theorem step (S R : Finset G) (ne : R.Nonempty) (b : ℕ) :
    (∃ F ⊆ S,F.card < b ∧ S ⊆ F+(R-R)) ∨
    ∃ F ⊆ S,F.card=b ∧ (F+R).card=b*R.card := by
  obtain ⟨F,sub,dis,cover⟩ := pack S R ne
  by_cases small : F.card<b
  · exact Or.inl ⟨F,sub,small,cover⟩
  obtain ⟨B,bt,size⟩ := exists_subset_card_eq (le_of_not_gt small)
  refine Or.inr ⟨B,bt.trans sub,size,?_⟩
  have disB : (B : Set G).PairwiseDisjoint (· +ᵥ R) := fun _ hx _ hy ne => dis (bt hx) (bt hy) ne
  rw [card_add_iff.mpr (pairwiseDisjoint_vadd_iff.mp disB),size]

#print axioms pack
#print axioms step

end Green39IteratedTranslatePacking
