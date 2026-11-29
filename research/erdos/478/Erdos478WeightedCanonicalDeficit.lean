import Erdos478ReturnCoefficientMeans
import Erdos478ShortCollisionAvoidance

/-! The weighted statistic on the full canonical positive interval and its exact finite support. -/
namespace Erdos478.ReturnSpectrum
open Finset SplittingDensity
noncomputable section

def weightedDeficit (w : ℕ → ℝ) (p : ℕ) := ∑ k∈range p,w k*coeff k p

theorem unit_weight (p : ℕ) : weightedDeficit (fun _ => 1) p=
    (p-1-((Ico 1 p).image (fun i => i.factorial%p)).card:ℕ) := by
  simp only [weightedDeficit,one_mul,coeff,←Nat.cast_sum,unit_deficit]

theorem outside_coeff {k p : ℕ} (h : p≤k) : coeff k p=0 := by
  rcases k with _|k
  · simp [coeff,layer,before]
  have empty : endpoints (k+1) p=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hj).1
    omega
  simp [coeff,positive_layer (Nat.succ_pos k),empty]

theorem low_coeff {k p : ℕ} (hp : p.Prime) (small : k<2) : coeff k p=0 := by
  interval_cases k
  · simp [coeff,layer,before]
  have empty : endpoints 1 p=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨b,eq⟩ := mem_filter.mp hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp b
    apply FirstCollision.no_gap_one hp
    refine ⟨j-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩
    · exact mem_Ico.mpr ⟨by omega,by omega⟩
    · simpa only [show j-1+1=j by omega] using eq
  simp [coeff,positive_layer (by decide : 0<1),empty]

theorem extend_weight {p M : ℕ} (h : p≤M) (w : ℕ → ℝ) :
    weightedDeficit w p=∑ k∈range M,w k*coeff k p := by
  apply sum_subset (range_mono h)
  intro k _ out
  rw [outside_coeff (by simpa using out),mul_zero]

#print axioms weightedDeficit
#print axioms unit_weight
#print axioms outside_coeff
#print axioms low_coeff
#print axioms extend_weight
end
end Erdos478.ReturnSpectrum
