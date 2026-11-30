import Green87PositiveHarmonicWitness
import Green87EvaluatedFailureRows
import Green87IncreasingPolynomialEvaluations

/-! Linear independence of the invariant-set limits for the exact
proportions in Green 87. This gives pairwise distinctness; the direction
of every comparison remains Cameron's monotonicity question. -/

namespace Green87InvariantProbabilityIndependence

open Finset Polynomial Filter Topology Green87BoundedCycleProfiles Green87ConditionedHighLengths
  Green87FailureProfileSum Green87ProfilePolynomialDegrees Green87PositiveHarmonicWitness
  Green87HarmonicLeadingCoefficient Green87PrimePowerProbabilitySeparation Green87FinitePartitionLaw
  Green87EvaluatedFailureRows

theorem failure_limit {L k : ℕ} (hL : 0 < L) (divs : ∀ i, 0 < i → i ≤ k → i ∣ L) :
    Tendsto (fun n => 1-Green87.i n k) atTop (𝓝 (aeval (argument L) (polynomial L k))) := by
  simp only [finite_sum,polynomial,map_sum]
  exact tendsto_finsetSum _ (fun b _ => limit_row hL divs b)

theorem zero_success (n : ℕ) : Green87.i n 0=1 := by
  have eq : (fun m : Multiset ℕ => ∃ T ≤ m,T.sum=0)=(fun _ => True) := by
    funext m
    exact propext ⟨fun _ => trivial,fun _ => Green87HarmonicDegreeObstruction.zero m⟩
  rw [probability,eq,total]

theorem strict_degree {L i j : ℕ} (lt : i < j) (bound : j ≤ L) : D L i < D L j := by
  unfold D
  apply sum_lt_sum_of_subset (show Icc 1 i ⊆ Icc 1 j from fun _ h => mem_Icc.mpr
    ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans lt.le⟩) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (fun h => lt.not_ge (mem_Icc.mp h).2) (Nat.div_pos bound (by omega))
  exact fun _ _ _ => Nat.zero_le _

noncomputable def successPoly (L k : ℕ) : ℚ[X] := if k=0 then 1 else 1-polynomial L k

theorem success_degree {L k : ℕ} (le : k ≤ L) : (successPoly L k).natDegree=D L k := by
  by_cases z : k=0
  · subst k; simp [successPoly,D]
  · have pos := Nat.pos_of_ne_zero z
    have h := strict_degree pos le
    simp [D] at h
    rw [successPoly,if_neg z,natDegree_sub_eq_right_of_natDegree_lt,precise_degree pos le]
    simpa [precise_degree pos le,D] using h

theorem independent (p : ℕ → ℝ) (limits : ∀ k, Tendsto (fun n => Green87.i n k) atTop (𝓝 (p k))) :
    LinearIndependent ℚ p := by
  apply Green87IncreasingPolynomialEvaluations.independent
  intro K
  let L := K.factorial
  have pos : 0 < L := Nat.factorial_pos _
  have large : K ≤ L := Nat.self_le_factorial _
  have divs (i) (hi : 0 < i) (le : i ≤ K) : i ∣ L := Nat.dvd_factorial hi le
  refine ⟨argument L,successPoly L,Green87TranscendentalPoissonBase.base pos,?_,?_,?_⟩
  · intro i bound
    by_cases z : i=0
    · subst i
      have eq : p 0=1 := tendsto_nhds_unique (limits 0) (by simpa [zero_success] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
      simp [successPoly,eq]
    · have actual := failure_limit pos (fun j hj hi => divs j hj (hi.trans bound))
      have eq := tendsto_nhds_unique (tendsto_const_nhds.sub (limits i)) actual
      rw [successPoly,if_neg z,map_sub,map_one]
      linarith
  · intro i hi
    by_cases z : i=0
    · simp [successPoly,z]
    · have gt := strict_degree (Nat.pos_of_ne_zero z) (hi.trans large)
      have hdeg := success_degree (hi.trans large)
      intro bad
      rw [bad,natDegree_zero] at hdeg
      omega
  · intro i j lt hj
    rw [success_degree (lt.le.trans (hj.trans large)),success_degree (hj.trans large)]
    exact strict_degree lt (hj.trans large)

theorem injective (p : ℕ → ℝ) (limits : ∀ k, Tendsto (fun n => Green87.i n k) atTop (𝓝 (p k))) :
    Function.Injective p := (independent p limits).injective

end Green87InvariantProbabilityIndependence

#print axioms Green87InvariantProbabilityIndependence.failure_limit
#print axioms Green87InvariantProbabilityIndependence.zero_success
#print axioms Green87InvariantProbabilityIndependence.strict_degree
#print axioms Green87InvariantProbabilityIndependence.successPoly
#print axioms Green87InvariantProbabilityIndependence.success_degree
#print axioms Green87InvariantProbabilityIndependence.independent
#print axioms Green87InvariantProbabilityIndependence.injective
