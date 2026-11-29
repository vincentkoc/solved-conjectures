import Erdos478CoarseCollisionBudget
import Erdos478CriticalFactorialWindows

/-! Quantitative prime fractions at a fixed multiple of the critical span. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

def criticalCap (α : ℝ) (p : ℕ) := ⌊α*scale p⌋₊

private theorem cap_multiple {α : ℝ} (nn : 0≤α) {X : ℕ} (hx : 2≤X) :
    (cap (criticalCap α) X:ℝ)≤1+2*α*scale X := by
  have xx : 1<(X:ℝ) := by exact_mod_cast hx
  have sx : 0≤scale X := rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (log_pos xx).le) _
  have pos : 0≤2*α*scale X := by positivity
  have bound : cap (criticalCap α) X≤⌊1+2*α*scale X⌋₊ := by
    apply max_le (Nat.le_floor (by norm_num only [Nat.cast_one];linarith only [pos]))
    apply Finset.sup_le
    intro p hp
    obtain ⟨pr,hi⟩ := mem_filter.mp hp
    have prime := (Nat.mem_primesLE.mp pr).2
    have sp : 0≤scale p := rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (log_pos (Nat.one_lt_cast.mpr prime.one_lt)).le) _
    have e := mul_le_mul_of_nonneg_left (scale_at_large_prime hx (Nat.mem_primesLE.mp pr).1 hi) nn
    have f : (criticalCap α p:ℝ)≤α*scale p := Nat.floor_le (mul_nonneg nn sp)
    apply (min_le_left (criticalCap α p) p).trans
    exact Nat.le_floor (by linarith only [f,e])
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le (by linarith))

def criticalFee : ℝ := 16+2304/log 2

theorem bounded_mean_at_multiple {α η : ℝ} (nn : 0≤α) (slack : 0<η) :
    ∀ f : ℕ→ℝ,(∀ p,f p≤1) → (∀ p,f p≤maximalEnergy p (criticalCap α p)) →
    ∀ᶠ X : ℕ in atTop,primeMean X f≤2*criticalFee*α+η := by
  intro f one below
  have fee : 0≤criticalFee := by unfold criticalFee;positivity
  have res : Tendsto (fun X : ℕ => (sqrt (X:ℝ)+1)/X.primeCounting+4/radius X+criticalFee/scale X) atTop (𝓝 0) := by
    simpa using (small_prime_mass.add (tendsto_const_nhds.div_atTop radius_grows (a:=(4:ℝ)))).add
      (tendsto_const_nhds.div_atTop scale_grows (a:=criticalFee))
  filter_upwards [chebyshev_denominator,radius_grows.eventually_ge_atTop 1,res.eventually_lt_const slack,
    scale_grows.eventually_gt_atTop 0,eventually_ge_atTop 3] with X pr rad small sx hx
  let b := criticalCap α
  have x : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have high (p : ℕ) (hp : p∈Nat.primesLE X) (hi : sqrt (X:ℝ)≤p) :
      f p≤2/((⌊radius X⌋₊:ℕ):ℝ)+cap b X/((⌊radius X⌋₊:ℕ):ℝ)^2+spanMass p (cap b X) ⌊radius X⌋₊ := by
    apply (below p).trans
    rw [←energy_trunc]
    apply (energy_mono p (trunc_le_cap b hp hi)).trans
    exact energy_max_bound (Nat.mem_primesLE.mp hp).2 (Nat.floor_pos.mpr rad)
  have raw := calibrate_collision_budget (by omega : 2≤X) (cap_pos b X) rad (by positivity : 0<log 2/2)
    pr (radius_usable hx (cap_le (by omega) _)) f (by norm_num : (0:ℝ)≤1) (fun p _ _ => one p) high
  have bound : primeMean X f≤(sqrt (X:ℝ)+1)/X.primeCounting+4/radius X+
      criticalFee*((cap b X:ℝ)/scale X) := by
    apply raw.trans_eq;rw [one_mul,radius_square x,criticalFee];ring
  have ratio : (cap b X:ℝ)/scale X≤1/scale X+2*α := by
    apply (div_le_iff₀ sx).mpr
    rw [add_mul,div_mul_cancel₀ _ sx.ne']
    exact cap_multiple nn (by omega)
  have cost := mul_le_mul_of_nonneg_left ratio fee
  change _≤(sqrt (X:ℝ)+1)/X.primeCounting+4/radius X+criticalFee*((cap b X:ℝ)/scale X) at bound
  change (sqrt (X:ℝ)+1)/X.primeCounting+4/radius X+criticalFee/scale X<η at small
  rw [mul_add,←div_eq_mul_one_div] at cost
  linarith only [bound,cost,small]

theorem critical_event_fraction {α e η : ℝ} (nn : 0≤α) (pos : 0<e) (extra : 0<η)
    (f : ℕ→ℝ) (unit : ∀ p,0≤f p ∧ f p≤1) (below : ∀ p,f p≤maximalEnergy p (criticalCap α p))
    (P : ℕ→Prop) (bad : ∀ p,p.Prime → ¬P p → e≤f p) :
    ∀ᶠ X : ℕ in atTop,1-(2*criticalFee*α+η)/e≤primeFraction X P := by
  filter_upwards [bounded_mean_at_multiple nn extra f (fun p => (unit p).2) below,fraction_complement P] with X cap compl
  have mark := (prime_markov X f (fun p _ => (unit p).1) pos (fun p => ¬P p)
    (fun p hp => bad p (Nat.mem_primesLE.mp hp).2)).trans (div_le_div_of_nonneg_right cap pos.le)
  linarith only [compl,mark]

#print axioms bounded_mean_at_multiple
#print axioms criticalCap
#print axioms criticalFee
#print axioms critical_event_fraction
end
end Erdos478.MaximalWindows