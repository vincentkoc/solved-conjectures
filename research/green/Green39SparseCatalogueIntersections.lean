import Green39FixedPatternInclusion
import Green39TripleCatalogue

/-! # Upper tails for the intersection of a uniform sample and a finite catalogue -/

open Finset Green39FixedPatternInclusion Green39IndependentSliceProbability Green39SliceExtensions
open Green39CatalogueTails Green39TripleCatalogue
open scoped Classical Pointwise

namespace Green39SparseCatalogueIntersections

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem tail (C : Finset G) {k t : ℕ} (fit : k≤Fintype.card G) (tk : t≤k)
    (pos : 0<Fintype.card G) :
    chance (fun A => t≤(A∩C).card) k ≤ C.card.choose t*((k:ℝ)/Fintype.card G)^t := by
  classical
  have eq (A : Finset G) : t≤(A∩C).card ↔ ∃ D∈C.powersetCard t,D⊆A := by
    constructor
    · intro h
      obtain ⟨D,sub,size⟩ := exists_subset_card_eq h
      exact ⟨D,mem_powersetCard.mpr ⟨sub.trans inter_subset_right,size⟩,sub.trans inter_subset_left⟩
    · rintro ⟨D,hd,sub⟩
      obtain ⟨dc,dt⟩ := mem_powersetCard.mp hd
      exact dt ▸ card_le_card (subset_inter sub dc)
  calc
    _ = chance (fun A => ∃ D∈C.powersetCard t,D⊆A) k := by simp_rw [eq]
    _ ≤ ∑ D∈C.powersetCard t,chance (fun A => D⊆A) k := chance_catalogue ..
    _ ≤ ∑ _D∈C.powersetCard t,((k:ℝ)/Fintype.card G)^t := by
      apply sum_le_sum
      intro D hd
      obtain ⟨_,dt⟩ := mem_powersetCard.mp hd
      simpa only [dt] using pattern_prob D fit pos (dt ▸ tk)
    _ = _ := by simp

theorem catalogue {ι : Type*} (I : Finset ι) (C : ι → Finset G) {k t cap : ℕ}
    (fit : k≤Fintype.card G) (tk : t≤k) (pos : 0<Fintype.card G)
    (sizes : ∀ i∈I,(C i).card ≤ cap) :
    chance (fun A => ∃ i∈I,t≤(A∩C i).card) k ≤
      I.card*cap.choose t*((k:ℝ)/Fintype.card G)^t := by
  calc
    _ ≤ ∑ i∈I,chance (fun A => t≤(A∩C i).card) k := chance_catalogue ..
    _ ≤ ∑ _i∈I,(cap.choose t:ℝ)*((k:ℝ)/Fintype.card G)^t := by
      apply sum_le_sum
      intro i hi
      apply (tail (C i) fit tk pos).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose t (sizes i hi)) (by positivity)
    _ = _ := by simp [mul_assoc]

#print axioms tail
#print axioms catalogue

end Green39SparseCatalogueIntersections
