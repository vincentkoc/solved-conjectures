import Mathlib

/-! # Small samples which detect all nonzero linear evaluations -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Submodule Module

/-- Select points with independent evaluation vectors from the original finite set. -/
theorem sample {α V : Type*} [Fintype α] [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (v : α → V) (Z : Finset α) :
    ∃ B ⊆ Z, B.card ≤ finrank (ZMod 2) V ∧
      ∀ L : V →ₗ[ZMod 2] ZMod 2, (∀ x ∈ B, L (v x) = 0) → ∀ x ∈ Z, L (v x) = 0 := by
  classical
  obtain ⟨T,sub,_,sp,ind⟩ := exists_linearIndepOn_extension (K:=ZMod 2) (v:=v)
    (show LinearIndepOn (ZMod 2) v (∅ : Set α) by simp) (Set.empty_subset (↑Z : Set α))
  let B := T.toFinset
  have card := ind.fintype_card_le_finrank
  refine ⟨B,?_,?_,?_⟩
  · intro x hx; exact sub (Set.mem_toFinset.mp hx)
  · simpa only [B,Set.toFinset_card] using card
  · intro L zero x hx
    have ker : span (ZMod 2) (v '' T) ≤ L.ker := by
      apply span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact zero y (Set.mem_toFinset.mpr hy)
    exact ker (sp ⟨x,hx,rfl⟩)

end Green51PopularBlockers

#print axioms Green51PopularBlockers.sample
