import Erdos478DensityOneAnchorImages

/-! A continuum of ordinary-prime window bounds for growing rational denominators. -/
namespace Erdos478.AnchoredMass
open Finset Real Filter Topology MaximalWindows
noncomputable section

theorem interpolated_windows {T Q : ℕ→ℕ} {c A : ℝ} (cn : 0≤c) (cu : c≤1) (an : 0≤A)
    (height : Tendsto (fun p : ℕ => (T p:ℝ)/sqrt ((p:ℝ)/(log p*(log p)^c)))
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0))
    (denominators : ∀ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime},log (Q p:ℝ)≤A*(log p)^c) :
    Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) (Q p))) atTop (𝓝 0) ∧
      DensityGuarantee T Q := by
  let w (p : ℕ) := (log (p:ℝ))^c
  let D (X : ℕ) := ⌊exp (A*w X)⌋₊
  have pos (p : ℕ) (hp : p.Prime) : 0<w p := rpow_pos_of_pos (log_pos (Nat.one_lt_cast.mpr hp.one_lt)) _
  have short := short_of_prime_ratio (s:=weightedScale w) (fun p hp => weighted_pos hp.one_lt (pos p hp)) height
  have logs : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have unit : ∀ᶠ X : ℕ in atTop,1≤w X := by
    filter_upwards [logs.eventually_ge_atTop 1] with X h using one_le_rpow h cn
  have comp : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,w X≤2*w p := by
    filter_upwards [eventually_ge_atTop 2] with X hx
    intro p hp
    obtain ⟨mem,hi⟩ := mem_filter.mp hp
    have lp := log_natCast_nonneg p
    have xp : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
    have ll := log_le_log (sqrt_pos.mpr xp) hi
    rw [log_sqrt xp.le] at ll
    have major := rpow_le_rpow (log_natCast_nonneg X) (show log (X:ℝ)≤2*log p by linarith) cn
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) lp] at major
    have two : (2:ℝ)^c≤2 := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) cu
    exact major.trans (mul_le_mul_of_nonneg_right two (rpow_nonneg lp _))
  have bound : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,Q p≤D X := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp denominators)
    filter_upwards [eventually_ge_atTop (N^2)] with X hx
    intro p hp
    obtain ⟨mem,hi⟩ := mem_filter.mp hp
    obtain ⟨px,prime⟩ := Nat.mem_primesLE.mp mem
    have root : (N:ℝ)≤sqrt X := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hx)
    have cmp : w p≤w X := rpow_le_rpow (log_natCast_nonneg p)
      (log_le_log (Nat.cast_pos.mpr prime.pos) (Nat.cast_le.mpr px)) cn
    exact Nat.le_floor (le_exp_of_log_le ((hN p (by exact_mod_cast root.trans hi) prime).trans
      (mul_le_mul_of_nonneg_left cmp an)))
  have cost : ∀ᶠ X : ℕ in atTop,1+log (min (highBudget T X) (D X):ℕ)≤(1+A)*w X := by
    filter_upwards [unit] with X u
    let M := min (highBudget T X) (D X)
    have le : (M:ℝ)≤exp (A*w X) := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (exp_pos _).le)
    have fee : log (M:ℝ)≤A*w X := by
      by_cases z : M=0
      · rw [z,Nat.cast_zero,log_zero];exact mul_nonneg an (by linarith)
      exact (log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))).mpr le
    change 1+log (M:ℝ)≤(1+A)*w X
    linarith only [fee,u]
  have mean := weighted_mean short (show 0≤1+A by linarith) pos unit comp bound cost
  exact ⟨mean,density_of_mean mean⟩

#print axioms interpolated_windows
end
end Erdos478.AnchoredMass
