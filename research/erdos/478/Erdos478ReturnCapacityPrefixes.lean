import Erdos478ReturnSpectrumEnvelope

/-! Prefix sums of the full per-gap capacity decide which levels saturation can reach. -/
namespace Erdos478.ReturnSpectrum
open Finset Filter Topology
noncomputable section

theorem capacity_sum (w : ℕ → ℝ) (M : ℕ) :
    ∑ k∈range M,capacity w k=∑ k∈Ico 2 M,w k*k := by
  have set : (range M).filter (fun k => 2≤k)=Ico 2 M := by ext; simp [and_comm]
  simp only [capacity,←sum_filter,set]

theorem prefix_near_total {w : ℕ → ℝ} (finite : Summable (capacity w)) {x : ℝ}
    (less : x<∑' k,capacity w k) : ∃ K : ℕ, x<∑ k∈Ico 2 (K+1),w k*k := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (finite.hasSum.tendsto_sum_nat.eventually_const_lt less)
  exact ⟨N,by simpa only [capacity_sum] using hn (N+1) (Nat.le_succ N)⟩

theorem prefix_above {w : ℕ → ℝ} (pos : ∀ k,0≤w k) (div : ¬Summable (capacity w)) (x : ℝ) :
    ∃ K : ℕ, x<∑ k∈Ico 2 (K+1),w k*k := by
  have nn (k) : 0≤capacity w k := by
    unfold capacity
    split
    · exact mul_nonneg (pos k) (Nat.cast_nonneg _)
    · exact le_rfl
  have grow := (not_summable_iff_tendsto_nat_atTop_of_nonneg nn).mp div
  obtain ⟨N,hn⟩ := eventually_atTop.mp (grow.eventually_gt_atTop x)
  exact ⟨N,by simpa only [capacity_sum] using hn (N+1) (Nat.le_succ N)⟩

#print axioms capacity_sum
#print axioms prefix_near_total
#print axioms prefix_above
end
end Erdos478.ReturnSpectrum
