import Erdos722CriticalRegularPackingLimits
import Erdos722HigherRankFailureFraction

/-! Explicit limiting upper bound on the proportion of all labels that fail to pack the regular orbit. -/
namespace Erdos722.HigherRegularPacking
open Finset Filter Topology
noncomputable section

def boundaryCost (r k : ℕ) : ℝ :=
  (if k=2*r+1 then oddBoundary r else 0)+(if k=2*r+2 then evenBoundary r else 0)

theorem failure_envelope_limit {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    Tendsto (fun v : ℕ => failureEnvelope v r k) atTop (𝓝 (boundaryCost r k)) := by
  let c : ℝ := if k=2*r+1 then oddBoundary r else 0
  have zero : Tendsto (fun v : ℕ => (v:ℝ)*pairEnvelope v r k 0) atTop (𝓝 c) := by
    by_cases h : k=2*r+1
    · simpa [c,h] using odd_boundary_limit r
    · simpa only [c,if_neg h] using (disjoint_rank_power_limit (show r≤k by omega)).vanish (by omega)
  have each (j : ℕ) (hj : j∈range r) :
      Tendsto (fun v : ℕ => (v:ℝ)*pairEnvelope v r k j) atTop (𝓝 (if j=0 then c else 0)) := by
    by_cases z : j=0
    · simpa [z] using zero
    · rw [if_neg z]
      exact positive_rank_cost_vanish (by omega) (Nat.pos_of_ne_zero z) (mem_range.mp hj).le large
  have terms := tendsto_finsetSum (range r) each
  have sum : Tendsto (fun v : ℕ => ∑ j∈range r,(v:ℝ)*pairEnvelope v r k j) atTop (𝓝 c) := by
    simpa [show 0<r by omega] using terms
  have self : Tendsto (fun v : ℕ => (v:ℝ)*selfEnvelope v r k) atTop (𝓝 (if k=2*r+2 then evenBoundary r else 0)) := by
    by_cases h : k=2*r+2
    · simpa [h] using even_boundary_limit r
    · rw [if_neg h]
      by_cases even : 2∣k
      · exact (even_self_power_limit (by omega : r≤k) even).vanish (by omega)
      · exact odd_self_cost_vanish rank large even
  exact sum.add self

theorem boundary_cost_lt_one {r k : ℕ} (rank : 2≤r) : boundaryCost r k<1 := by
  by_cases odd : k=2*r+1
  · simpa [boundaryCost,odd] using odd_boundary_lt_one rank
  · by_cases even : k=2*r+2
    · simpa only [boundaryCost,if_neg odd,if_pos even,zero_add] using even_boundary_lt_one rank
    · simp [boundaryCost,odd,even]

#print axioms failure_envelope_limit
#print axioms boundary_cost_lt_one
end
end Erdos722.HigherRegularPacking
