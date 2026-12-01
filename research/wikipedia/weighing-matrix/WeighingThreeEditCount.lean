import WeighingThreePacking

/-! Entrywise edit distance when the packed rows agree. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

variable {n : ℕ}

def changedInRow (W V : Square n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => W i j≠V i j)

def editCount (W V : Square n) : ℕ := ∑ i,(changedInRow W V i).card

theorem changed_le (W V : Square n) (i : Fin n) :
    (changedInRow W V i).card≤(support W i).card+(support V i).card := by
  apply (card_le_card (show changedInRow W V i ⊆ support W i ∪ support V i from ?_)).trans (card_union_le _ _)
  intro c hc
  have hh := (mem_filter.mp hc).2
  simp only [mem_union,mem_support]
  by_contra! hn
  exact hh (hn.1.trans hn.2.symm)

theorem distance_on_remainder {W V : Square n} (hw : Ternary W) (hv : IsWeighingMatrix 3 V)
    (hkeep : ∀ i∈rowCover W,∀ j,V i j=W i j) :
    (editCount W V:ℤ)≤6*(((rowCover W)ᶜ).card:ℤ)+energy W := by
  have cv (i : Fin n) : (support V i).card=3 := by
    apply clean_card hv.1
    intro j
    have hzero : gramError V=0 := by simp [gramError,hv.2]
    rw [hzero]
    rfl
  have empty (i : Fin n) (hi : i∈rowCover W) : changedInRow W V i=∅ := by
    ext j
    simp [changedInRow,hkeep i hi]
  have er : editCount W V = ∑ i∈(rowCover W)ᶜ,(changedInRow W V i).card := by
    apply (sum_subset (subset_univ _) (fun i _ hi => ?_)).symm
    rw [empty i (by simpa using hi),card_empty]
  rw [er,Nat.cast_sum]
  calc
    _ ≤ ∑ i∈(rowCover W)ᶜ,(6+rowEnergy W i) := by
      apply sum_le_sum
      intro i _
      have h₁ := changed_le W V i
      rw [cv i] at h₁
      have h₂ := degree_le_rowEnergy W hw i
      omega
    _ = 6*(((rowCover W)ᶜ).card:ℤ)+∑ i∈(rowCover W)ᶜ,rowEnergy W i := by rw [sum_add_distrib]; simp [mul_comm]
    _ ≤ _ := add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => rowEnergy_nonneg W i)) _

#print axioms WeighingMatrix.ThreeStability.distance_on_remainder

end WeighingMatrix.ThreeStability
