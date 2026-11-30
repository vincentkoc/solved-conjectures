import Green87HarmonicLeadingCoefficient

/-! The profile of k−1 fixed points gives a positive top coefficient at
every positive k, including the empty low profile at k=1. -/

namespace Green87PositiveHarmonicWitness

open Finset Polynomial Multiset Green87HarmonicDegreeObstruction Green87BoundedCycleProfiles
  Green87ConditionedHighLengths Green87FailureProfileSum Green87ProfilePolynomialDegrees
  Green87HarmonicLeadingCoefficient Green87SingleLargeCycle Green87CappedCyclePolynomials

theorem witness {k : ℕ} (hk : 0 < k) : ∃ b∈good k, forbidden b=high k := by
  let m := replicate (k-1) 1
  let b := observe k m
  have pos : 0∉m := by simp [m,Multiset.mem_replicate]
  have same : low k m=m := by
    apply Multiset.filter_eq_self.mpr
    intro v hv
    have eq : v=1 := eq_of_mem_replicate hv
    have one : k≠1 := by rintro rfl; simp [m] at hv
    omega
  have bridge (q) (h : q ≤ k) : Hits m q ↔ Hits (model k (value b)) q := by
    simpa [same] using hits_iff h pos (value b) ((observed m b).mp rfl)
  obtain ⟨fail,allH⟩ := ones_witness hk
  refine ⟨b,mem_good.mpr (fun hit => fail ((bridge _ le_rfl).mpr hit)),?_⟩
  apply Finset.Subset.antisymm (subset_high _)
  intro j hj
  have near := mem_Ioc.mp hj
  exact mem_forbidden.mpr ⟨near,(bridge _ (Nat.sub_le _ _)).mp (allH _ near.1 near.2)⟩

noncomputable def polynomial (L k : ℕ) : ℚ[X] :=
  ∑ b∈good k,rowPoly L k (lengths k) (forbidden b) (value b)

theorem leading_positive {L k : ℕ} (hk : 0 < k) (hle : k ≤ L) :
    0 < (polynomial L k).coeff (D L k) := by
  classical
  rw [polynomial,finsetSum_coeff]
  obtain ⟨b,hb,allH⟩ := witness hk
  apply Finset.sum_pos'
  · intro v hv
    rw [leading hle hv]
    split_ifs
    · exact prod_nonneg (fun i hi => (coefficient_pos (Finset.mem_Icc.mp hi).1 _).le)
    · rfl
  · refine ⟨b,hb,?_⟩
    rw [leading hle hb,if_pos allH]
    exact prod_pos (fun i hi => coefficient_pos (Finset.mem_Icc.mp hi).1 _)

theorem precise_degree {L k : ℕ} (hk : 0 < k) (hle : k ≤ L) :
    (polynomial L k).natDegree=D L k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (ne_of_gt (leading_positive hk hle))
  exact natDegree_sum_le_of_forall_le _ _ (fun b _ => row_bound b)

end Green87PositiveHarmonicWitness

#print axioms Green87PositiveHarmonicWitness.witness
#print axioms Green87PositiveHarmonicWitness.polynomial
#print axioms Green87PositiveHarmonicWitness.leading_positive
#print axioms Green87PositiveHarmonicWitness.precise_degree
