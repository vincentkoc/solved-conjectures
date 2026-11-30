import Green87FailureProfileSum
import Green87ProfilePolynomialDegrees

/-! The top harmonic exponent has no negative contribution. Profiles
omitting any long-cycle restriction have strictly smaller degree. -/

namespace Green87HarmonicLeadingCoefficient

open Finset Polynomial Green87HarmonicDegreeObstruction Green87BoundedCycleProfiles
  Green87ConditionedHighLengths Green87FailureProfileSum Green87ProfilePolynomialDegrees
  Green87SingleLargeCycle Green87CappedCyclePolynomials

def D (L k : ℕ) : ℕ := ∑ i∈Icc 1 k,L/i

theorem decompose (L k : ℕ) :
    D L k=(∑ i∈lengths k,L/i)+(∑ i∈high k,L/i) := by
  have union : Icc 1 k=lengths k∪high k := by ext i; simp [lengths,high]; omega
  have dis : Disjoint (lengths k) (high k) := by
    apply Finset.disjoint_left.mpr
    intro i hI hJ
    exact (not_le.mpr (mem_Ioc.mp hJ).1) (mem_Icc.mp hI).2
  rw [D,union,sum_union dis]

theorem all_unsaturated {k : ℕ} {b : Profile k} (hg : b∈good k) (full : forbidden b=high k) :
    ∀ i∈lengths k,value b i≠k := by
  intro i hi
  have allHigh (j) (large : k/2 < j) (small : j ≤ k) : Hits (model k (value b)) (k-j) := by
    have hj : j∈forbidden b := full ▸ (mem_Ioc.mpr ⟨large,small⟩)
    exact (mem_forbidden.mp hj).2
  have both := mem_Icc.mp hi
  have lt := unsaturated (mem_good.mp hg) allHigh both.1 both.2
  rw [count_model,if_pos hi] at lt
  exact ne_of_lt (lt.trans_le (Nat.div_le_self _ _))

theorem row_bound {k L : ℕ} (b : Profile k) :
    (rowPoly L k (lengths k) (forbidden b) (value b)).natDegree ≤ D L k := by
  rw [decompose]
  apply (row_deg ..).trans
  exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_high b)) _

theorem leading {k L : ℕ} (largeL : k ≤ L) {b : Profile k} (hg : b∈good k) :
    (rowPoly L k (lengths k) (forbidden b) (value b)).coeff (D L k)=
    if forbidden b=high k then ∏ i∈lengths k,coefficient i (value b i) else 0 := by
  classical
  by_cases full : forbidden b=high k
  · rw [if_pos full,monomial_row _ _ _ _ _ (all_unsaturated hg full),full,←decompose,
      coeff_C_mul_X_pow,if_pos rfl]
  · rw [if_neg full]
    apply coeff_eq_zero_of_natDegree_lt
    apply (row_deg ..).trans_lt
    rw [decompose]
    apply Nat.add_lt_add_left
    obtain ⟨j,hj,out⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne (subset_high b) full)
    have hi := mem_Ioc.mp hj
    exact sum_lt_sum_of_subset (subset_high b) hj out (Nat.div_pos (hi.2.trans largeL) (by omega))
      (fun _ _ _ => Nat.zero_le _)

end Green87HarmonicLeadingCoefficient

#print axioms Green87HarmonicLeadingCoefficient.D
#print axioms Green87HarmonicLeadingCoefficient.decompose
#print axioms Green87HarmonicLeadingCoefficient.all_unsaturated
#print axioms Green87HarmonicLeadingCoefficient.row_bound
#print axioms Green87HarmonicLeadingCoefficient.leading
