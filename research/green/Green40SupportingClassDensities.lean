import Green40CapacityThresholds
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Limiting covering densities at the supporting lengths of each class -/

open Finset Filter Topology Asymptotics Green40 Green40BallVolumeGrowth Green40CapacityThresholds
  Green40OptimalRedundancy Green40ResidueLengthLimits
open scoped Classical

namespace Green40SupportingClassDensities

theorem volume_sandwich (R N : ℕ) : N.choose R ≤ vol R N ∧ vol R N ≤ (N+R).choose R := by
  rw [vol_eq]
  constructor
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le (N.choose i.val)) (Finset.mem_univ (Fin.last R))
  · rw [Fin.sum_univ_eq_sum_range (fun i => N.choose i),Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le R i))

private theorem choose_scaled {n : ℕ → ℕ} {L : ℝ} (R : ℕ)
    (up : Tendsto n atTop atTop) (scaled : Tendsto (fun k => (n k : ℝ)/2^k) atTop (𝓝 L)) :
    Tendsto (fun k => ((n k).choose R : ℝ)/((2:ℝ)^k)^R) atTop (𝓝 (L^R/R.factorial)) := by
  have nz : ∀ᶠ i : ℕ in atTop, (i : ℝ)^R/R.factorial ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    positivity
  have rat := ((isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose R)).comp up
  have lim := rat.mul ((scaled.pow R).div_const (R.factorial : ℝ))
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [up.eventually_ge_atTop 1] with k hk
  change (((n k).choose R : ℝ)/((n k : ℝ)^R/R.factorial)) *
    (((n k : ℝ)/2^k)^R/R.factorial) = _
  have npos : 0 < (n k : ℝ) := by exact_mod_cast hk
  have fac : (R.factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

noncomputable def rate (R d : ℕ) : ℝ := (vol R (shortest R d) : ℝ)/2^d
noncomputable def classDensity (R j : ℕ) : ℝ := (coefficient R j)^R/R.factorial/2^j

theorem class_index_tendsto {R : ℕ} (hR : 0 < R) (j : ℕ) :
    Tendsto (fun k : ℕ => j+R*k) atTop atTop := by
  exact tendsto_atTop_atTop.mpr fun b => ⟨b,fun k hk => hk.trans ((Nat.le_mul_of_pos_left k hR).trans (Nat.le_add_left _ _))⟩

theorem rate_tendsto {R : ℕ} (hR : 0 < R) (j : ℕ) :
    Tendsto (fun k => rate R (j+R*k)) atTop (𝓝 (classDensity R j)) := by
  let n := fun k => shortest R (j+R*k)
  have up : Tendsto n atTop atTop := (shortest_unbounded hR).comp (class_index_tendsto hR j)
  have up' : Tendsto (fun k => n k+R) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right ..) up
  have norm' : Tendsto (fun k => ((n k+R : ℕ) : ℝ)/2^k) atTop (𝓝 (coefficient R j)) := by
    convert shifted_tendsto hR j using 1
    ext k
    simp [n,shifted]
  have lo := choose_scaled R up (normalized_tendsto hR j)
  have hi := choose_scaled R up' norm'
  have lim : Tendsto (fun k => (vol R (n k) : ℝ)/((2:ℝ)^k)^R) atTop (𝓝 ((coefficient R j)^R/R.factorial)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    · intro k
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le (α:=ℝ)).mpr (volume_sandwich R (n k)).1
    · intro k
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le (α:=ℝ)).mpr (volume_sandwich R (n k)).2
  apply (lim.div_const ((2:ℝ)^j)).congr
  intro k
  dsimp [n,rate]
  rw [pow_add,Nat.mul_comm R k,pow_mul]
  ring

#print axioms volume_sandwich
#print axioms rate_tendsto
end Green40SupportingClassDensities
