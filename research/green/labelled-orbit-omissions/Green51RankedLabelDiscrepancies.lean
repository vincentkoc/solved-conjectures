import Green51TraceLabelInclusions

/-! # Total inclusion discrepancy from lower-rank trace cells -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def traceDifference (x : Fin r → K×K) (w : F) (n : ℕ) : ℝ :=
  |passingMass x (fun _ => w) n-(rate n)^r|

theorem full_discrepancy (D : Finset (K×K)) (w : F) (n r : ℕ) :
    (∑ x∈distinctRows D r r,traceDifference x w n)=0 := by
  apply sum_eq_zero
  intro x hx
  have rk := ((rank_row_mem D x).mp ((distinct_row_mem D x).mp hx).1).2
  simp [traceDifference,passing_mass_full _ _ _ rk,rate]

theorem rank_discrepancy (D : Finset (K×K)) (w : F) (n r d : ℕ) (lt : d<r)
    (ε : ℝ) (ep : 0≤ε) (pairs : ∀ a,((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    (∑ x∈distinctRows D r d,traceDifference x w n) ≤
      (patternCount r d:ℝ)*(D.card*rate n)^d*ε := by
  calc
    _ ≤ ∑ _∈distinctRows D r d,(rate n)^d := by
      apply sum_le_sum
      intro x hx
      simpa only [((rank_row_mem D x).mp ((distinct_row_mem D x).mp hx).1).2,traceDifference] using
        tuple_discrepancy x w n
    _ = ((distinctRows D r d).card:ℝ)*(rate n)^d := by simp
    _ ≤ (Fintype.card (Fin r → Finset (Fin d))*((D.card:ℝ)^d*ε))*(rate n)^d :=
      mul_le_mul_of_nonneg_right (distinct_row_count D lt ep pairs) (by unfold rate;positivity)
    _ = _ := by unfold patternCount;rw [mul_pow];ring

theorem ordered_discrepancy (D : Finset (K×K)) (nz : ∀ y∈D,y≠0) (w : F) (n r : ℕ)
    (ε : ℝ) (ep : 0≤ε) (pairs : ∀ a,((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    (∑ x∈distinctDraws D r,traceDifference x w n) ≤
      ∑ d∈range r,(patternCount r d:ℝ)*(D.card*rate n)^d*ε := by
  classical
  have forward : ∀ x∈distinctDraws D r,tupleRank x∈range (r+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (rank_le_length x))
  have part := (sum_fiberwise_of_maps_to forward (fun x => traceDifference x w n)).symm
  simp_rw [rank_filter D nz r] at part
  rw [part,sum_range_succ,full_discrepancy,add_zero]
  exact sum_le_sum (fun d hd => rank_discrepancy D w n r d (mem_range.mp hd) ε ep pairs)

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.traceDifference
#print axioms Green51LabelledOmissions.full_discrepancy
#print axioms Green51LabelledOmissions.rank_discrepancy
#print axioms Green51LabelledOmissions.ordered_discrepancy
