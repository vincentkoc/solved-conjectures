import Erdos722AffineQuarticLines

/-! External and internal membership in the affine chart. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [CharP K 2] in
theorem infty_iff_first {a b c d : K} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a,b,c,d} : Finset K) ∈ row (∞ : OnePoint K) ↔ firstCoeff a b c d = 0 := by
  rw [mem_row]
  simp [coordinates,firstCoeff,hab,hac,had,hbc,hbd,hcd,add_assoc]

theorem five_labels {B : Finset K} (hc : B.card = 4) (hf : (labels B).card = 5) :
    labels B = insert ∞ (B.map finiteLabel) := by
  classical
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp hc
  obtain ⟨hx,hy⟩ := (five_iff_coefficients h₁ h₂ h₃ h₄ h₅ h₆).mp hf
  have hi := (infty_iff_first h₁ h₂ h₃ h₄ h₅ h₆).mpr hx
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rw [mem_labels]
    rcases mem_insert.mp hz with rfl|hz
    · exact hi
    · obtain ⟨t, ht, rfl⟩ := mem_map.mp hz
      apply (internal_criterion h₁ h₂ h₃ h₄ h₅ h₆ ht).mpr
      rw [hx,hy,mul_zero]
  · rw [hf, card_insert_of_notMem (infinite_outside _), card_map, hc]

/-- Intersecting the affine row and a finite row forces a fivefold block through the pole. -/
theorem affine_intersection (B : Finset K) (t : K) :
    B ∈ row (∞ : OnePoint K) ∧ B ∈ row (↑t : OnePoint K) ↔
      B.card = 4 ∧ (labels B).card = 5 ∧ t ∈ B := by
  classical
  constructor
  · rintro ⟨hi,ht⟩
    have hc := ((mem_row _ _).mp hi).1
    have hin : t ∈ B := by
      by_contra hn
      obtain ⟨w,_,hu⟩ := unique_external B hc
      have hw := hu ∞ ⟨infinite_outside B,hi⟩
      have hw' := hu (↑t) ⟨fun hh ↦ hn ((mem_finiteLabel _ _).mp hh),ht⟩
      exact coe_ne_infty t (hw'.trans hw.symm)
    refine ⟨hc,?_,hin⟩
    obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp hc
    have hx := (infty_iff_first h₁ h₂ h₃ h₄ h₅ h₆).mp hi
    have hy := (internal_criterion h₁ h₂ h₃ h₄ h₅ h₆ hin).mp ht
    exact (five_iff_coefficients h₁ h₂ h₃ h₄ h₅ h₆).mpr ⟨hx,by simpa [hx] using hy⟩
  · rintro ⟨hc,hf,ht⟩
    have hh := five_labels hc hf
    rw [← mem_labels, ← mem_labels, hh]
    exact ⟨mem_insert_self _ _, mem_insert_of_mem ((mem_finiteLabel B t).mpr ht)⟩

/-- Every four-set belongs to one of the q+1 complete systems on K. -/
theorem common_cover :
    (∀ t : OnePoint K, (row t).IsBlockDesign 3 4) ∧
    ∀ B : Finset K, B.card = 4 → ∃ t : OnePoint K, B ∈ row t := by
  refine ⟨row_design,fun B hc ↦ ?_⟩
  obtain ⟨t,ht,_⟩ := unique_external B hc
  exact ⟨t, ht.2⟩

#print axioms five_labels
#print axioms affine_intersection
#print axioms common_cover
end Erdos722.FoldedSystems
