import Green51CubicStoppingWindowLimits
import Green51EvenCubicWaitingLimit
import Green51BinaryRankWaitingLimit

/-! # expected number of graph rows needed for a cover in each parity -/

open scoped Pointwise

open Filter Module Green51FibreBalance Green51EvenRelationCovers Green51PowerOrbitOptima
open Green51CubicMatrixProfile Green51ConditionalPlaneRanks
open scoped Topology Classical

namespace Green51CubicStoppingTimes

universe u
variable {K : ℕ → Type u} [∀ i, Field (K i)] [∀ i, CharP (K i) 2] [∀ i, Algebra F (K i)]
  [∀ i, Fintype (K i)] {m e : ℕ → ℕ}

theorem parity_mean (phase : Prop) [Decidable phase] (par : ∀ i, Even (m i) ↔ phase)
    (grow : Tendsto m atTop atTop) (dim : ∀ i, finrank F (K i)=m i) (z : ∀ i,ℕ → K i)
    (full : ∀ i, ∀ s : K i,s≠0 ↔ s∈orbit (K i) (2^(e i+m i)-3)) :
    Tendsto (fun i => meanTime (z i) (e i)-2*(m i:ℝ)) atTop
      (𝓝 (if phase then (1:ℝ) else ∑' k,waitingWeight k)) := by
  have geo := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
  have large := grow.eventually (eventually_ge_atTop 2)
  have ul := tendsto_tsum_of_dominated_convergence geo
    (fun b => upper_limit b phase par grow dim z full)
    (large.mono (fun i hi b => by
      rw [Real.norm_eq_abs]
      exact (tail_bounds hi (dim i) (z i) (e i) b (full i)).1))
  have ll := tendsto_tsum_of_dominated_convergence geo
    (fun b => lower_limit b phase par grow dim z full)
    (large.mono (fun i hi b => by
      rw [Real.norm_eq_abs]
      exact (tail_bounds hi (dim i) (z i) (e i) b (full i)).2))
  have both := (ul.sub ll).congr' (large.mono (fun i hi => (centered hi (dim i) (z i) (e i) (full i)).symm))
  by_cases hp : phase
  · simpa only [if_pos hp,even_waiting_mean] using both
  · simpa only [if_neg hp,tsum_zero,sub_zero,rank_waiting_mean] using both

theorem exponent_two_mean (phase : Prop) [Decidable phase] (par : ∀ i, Even (m i) ↔ phase)
    (grow : Tendsto m atTop atTop) (dim : ∀ i, finrank F (K i)=m i) (z : ∀ i,ℕ → K i) :
    Tendsto (fun i => meanTime (z i) 2-2*(m i:ℝ)) atTop
      (𝓝 (if phase then (1:ℝ) else ∑' k,waitingWeight k)) := by
  apply parity_mean (e := fun _ => 2) phase par grow dim z
  intro i
  have card : Fintype.card (K i)=2^(m i) := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim i]
  exact Green51CriticalCubicParity.exponent_two_orbit card

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.parity_mean
#print axioms Green51CubicStoppingTimes.exponent_two_mean
