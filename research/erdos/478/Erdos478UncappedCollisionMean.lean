import Erdos478SmallPrimeCollisionMass
import Erdos478CriticalMaximalMean

/-! The ordinary first moment of the maximum uncapped collision count per unit span. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology
noncomputable section

theorem energy_mean_at_cutoff (b : ℕ→ℕ) {C : ℕ} (coarse : ∀ p : ℕ,(b p:ℝ)≤C+sqrt p) :
    ∀ᶠ X : ℕ in atTop,primeMean X (fun p => maximalEnergy p (b p)) ≤
      ((C:ℝ)+1+sqrt (sqrt (X:ℝ)))*((sqrt (X:ℝ)+1)/X.primeCounting)+4/radius X+
        (16+2304/log 2)*((cap b X:ℝ)/scale X) := by
  filter_upwards [chebyshev_denominator,radius_grows.eventually_ge_atTop 1,eventually_ge_atTop 3] with X pr rad large
  have x : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  let B := cap b X
  let L := (C:ℝ)+1+sqrt (sqrt (X:ℝ))
  let r := ⌊radius X⌋₊
  have low (p : ℕ) (_ : p∈Nat.primesLE X) (h : (p:ℝ)<sqrt X) : maximalEnergy p (b p)≤L := by
    have root := sqrt_le_sqrt h.le
    dsimp only [L];linarith only [root,coarse p,energy_coarse p (b p)]
  have high (p : ℕ) (hp : p∈Nat.primesLE X) (h : sqrt (X:ℝ)≤p) :
      maximalEnergy p (b p)≤2/(r:ℝ)+B/(r:ℝ)^2+spanMass p B r := by
    rw [←energy_trunc]
    exact (energy_mono p (trunc_le_cap b hp h)).trans (energy_max_bound (Nat.mem_primesLE.mp hp).2 (Nat.floor_pos.mpr rad))
  have raw := calibrate_collision_budget (by omega : 2≤X) (cap_pos b X) rad
    (by positivity : 0<log 2/2) pr (radius_usable large (cap_le (by omega) b))
    (fun p => maximalEnergy p (b p)) (show 0≤L by dsimp only [L];positivity) low high
  apply raw.trans_eq
  rw [radius_square x];dsimp only [L,B];ring

theorem critical_energy_mean {b : ℕ→ℕ} (short : Tendsto (fun n : ℕ => (b n:ℝ)/scale n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => primeMean X (fun p => maximalEnergy p (b p))) atTop (𝓝 0) := by
  obtain ⟨C,coarse⟩ := subcritical_sqrt_bound short
  have radiusTerm : Tendsto (fun X : ℕ => 4/radius X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop radius_grows
  have up := ((small_energy_cost ((C:ℝ)+1)).add radiusTerm).add ((cap_negligible short).const_mul (16+2304/log 2))
  simp only [mul_zero,add_zero] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall fun _ => mean_nonneg (fun _ _ => energy_nonneg ..)) (energy_mean_at_cutoff b coarse)

#print axioms energy_mean_at_cutoff
#print axioms critical_energy_mean
end
end Erdos478.MaximalWindows