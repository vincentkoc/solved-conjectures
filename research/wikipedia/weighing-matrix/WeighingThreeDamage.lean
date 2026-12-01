import WeighingThreeSupports

/-! Integral bounds for the count and total degree of rows with nonzero Gram error. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

variable {n : ℕ} (W : Square n)

def rowEnergy (i : Fin n) : ℤ := ∑ j,(gramError W i j)^2

def damaged : Finset (Fin n) := univ.filter (fun i => rowEnergy W i≠0)

theorem rowEnergy_nonneg (i : Fin n) : 0≤rowEnergy W i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem damaged_iff {i : Fin n} : i∈damaged W ↔ ¬Clean W i := by
  have h : rowEnergy W i=0 ↔ Clean W i := by
    constructor
    · intro h j
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h j (mem_univ j))
    · intro hh
      exact sum_eq_zero fun j _ => by rw [hh j]; norm_num
  simp [damaged,h]

theorem one_le_rowEnergy {i : Fin n} (hi : i∈damaged W) : 1≤rowEnergy W i := by
  have hm : rowEnergy W i≠0 := (mem_filter.mp hi).2
  have := rowEnergy_nonneg W i
  omega

theorem damaged_count : ((damaged W).card:ℤ) ≤ energy W := calc
  _ = ∑ _∈damaged W,(1:ℤ) := by simp
  _ ≤ ∑ i∈damaged W,rowEnergy W i := sum_le_sum fun i hi => one_le_rowEnergy W hi
  _ ≤ ∑ i,rowEnergy W i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => rowEnergy_nonneg W i)
  _ = _ := rfl

theorem degree_minus_three (ht : Ternary W) (i : Fin n) :
    ((support W i).card:ℤ)-3=gramError W i i := by
  change _ = (W*W.transpose) i i-(3:Square n) i i
  simp only [Matrix.mul_apply,Matrix.transpose_apply,norm_eq_card ht]
  simp [Matrix.ofNat_apply]

theorem degree_le_rowEnergy (ht : Ternary W) (i : Fin n) :
    ((support W i).card:ℤ)≤3+rowEnergy W i := by
  have hl : (gramError W i i)^2≤rowEnergy W i :=
    single_le_sum (fun j _ => sq_nonneg (gramError W i j)) (mem_univ i)
  have hz := degree_minus_three W ht i
  have ha : gramError W i i ≤ (gramError W i i)^2 := by
    by_cases h : 1≤gramError W i i
    · nlinarith [mul_nonneg (show 0≤gramError W i i by omega) (show 0≤gramError W i i-1 by omega)]
    · have := sq_nonneg (gramError W i i)
      omega
  omega

theorem damaged_support (ht : Ternary W) :
    (∑ i∈damaged W,((support W i).card:ℤ)) ≤ 4*energy W := calc
  _ ≤ ∑ i∈damaged W,(3+rowEnergy W i) := sum_le_sum fun i _ => degree_le_rowEnergy W ht i
  _ = 3*((damaged W).card:ℤ)+∑ i∈damaged W,rowEnergy W i := by rw [sum_add_distrib]; simp [mul_comm]
  _ ≤ 3*((damaged W).card:ℤ)+energy W := by
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => rowEnergy_nonneg W i)) _
  _ ≤ _ := by linarith [damaged_count W]

#print axioms WeighingMatrix.ThreeStability.damaged_count
#print axioms WeighingMatrix.ThreeStability.damaged_support

end WeighingMatrix.ThreeStability
