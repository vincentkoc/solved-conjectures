import Erdos349GeometricCertificate
import FormalConjectures.ErdosProblems.«349»

/-! Finite-prefix certificates for Erdős 349 on the open strip 1 < r < 2.
The pinned question takes a set of values starting at exponent zero. Graham
takes separate indices starting at exponent one. -/

namespace Erdos349Prefix

/-- Test the finite prefix with equal weights identified. -/
def valueCertificate (t r : ℝ) : Prop := certified (term t r) id t r

/-- Test the finite prefix starting at exponent one, retaining every index. -/
def indexCertificate (t r : ℝ) : Prop := certified id (fun i => term t r (i+1)) (t*r) r

theorem value_complete (t r : ℝ) : Erdos349.IsGoodPair t r ↔ complete (term t r) id := by
  unfold Erdos349.IsGoodPair IsAddComplete complete
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun m => by
    simp only [subsetSums, Set.mem_ofPred_eq, represented, id_eq]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem index_complete (t r : ℝ) :
    IsAddCompleteNatSeq' (fun i : ℕ => ⌊t * r^(i+1)⌋) ↔ complete id (fun i => term t r (i+1)) := by
  unfold IsAddCompleteNatSeq' complete
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun m => by
    simp only [subseqSums', Set.mem_ofPred_eq, represented, Set.range_id, Set.subset_univ,
      true_and, term]
    exact exists_congr fun _ => eq_comm

/-- Reduction for the literal pinned value-set predicate. -/
theorem isGoodPair_iff_valueCertificate {t r : ℝ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2) :
    Erdos349.IsGoodPair t r ↔ valueCertificate t r :=
  (value_complete t r).trans (complete_iff_certified ht hr h2 _ _ fun _ => rfl)

/-- Reduction for the exponent-one indexed sequence of the original question. -/
theorem indexed_iff_indexCertificate {t r : ℝ} (ht : 0 < t) (hr : 1 < r) (h2 : r < 2) :
    IsAddCompleteNatSeq' (fun i : ℕ => ⌊t * r^(i+1)⌋) ↔ indexCertificate t r := by
  refine (index_complete t r).trans (complete_iff_certified (mul_pos ht (by linarith)) hr h2 _ _ ?_)
  intro i
  change ⌊t*r^(i+1)⌋ = ⌊(t*r)*r^i⌋
  rw [pow_succ, mul_right_comm, mul_assoc]

end Erdos349Prefix

#print axioms Erdos349Prefix.isGoodPair_iff_valueCertificate
#print axioms Erdos349Prefix.indexed_iff_indexCertificate
