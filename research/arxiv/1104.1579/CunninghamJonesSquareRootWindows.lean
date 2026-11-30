import CunninghamJonesMaskedDensity

/-! Uniform prime-base density over all sample sizes in each clear tile. -/
namespace CunninghamChain.JonesParameterScales
open Finset Filter Real JonesOrderGrid
open scoped Topology Classical
noncomputable section

private theorem width_le {T : ℕ → ℕ} (width : Tendsto (fun X : ℕ => (T X:ℝ)/sqrt X) atTop (𝓝 0)) :
    ∀ᶠ X in atTop,T X≤X := by
  filter_upwards [width.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1] with X w x
  have xr : (1:ℝ)≤X := by exact_mod_cast x
  have xp : (0:ℝ)<X := by linarith
  have st := (div_lt_iff₀ (sqrt_pos.mpr xp)).mp w
  have lb : 1 ≤ sqrt (X:ℝ) := one_le_sqrt.mpr xr
  have hi : sqrt (X:ℝ) ≤ X := by nlinarith only [lb,sq_sqrt xp.le,sq_nonneg (sqrt (X:ℝ)-1)]
  exact_mod_cast (show (T X:ℝ) ≤ X by linarith only [st,hi])

theorem one_omission {T : ℕ → ℕ} (width : Tendsto (fun X : ℕ => (T X:ℝ)/sqrt X) atTop (𝓝 0)) :
    (∀ᶠ X in atTop,(candidates (cutoff X) (T X)).card ≤ 1) ∧
    Tendsto (fun X : ℕ => ((badOutside (T X) X (candidates (cutoff X) (T X))).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  refine ⟨?_,masked_density width⟩
  filter_upwards [eventually_ge_atTop (scale 10),width_le width] with X hx ht
  exact mask_card hx ht

theorem clear_windows {T : ℕ → ℕ} (width : Tendsto (fun X : ℕ => (T X:ℝ)/sqrt X) atTop (𝓝 0))
    {ε : ℝ} (positive : 0<ε) :
    ∀ᶠ k in atTop, ¬suspect k → ∀ X : ℕ, scale (k+4) ≤ X → X ≤ scale (k+5) →
      ((badBases (T X) X).card:ℝ)/X.primeCounting < ε := by
  have both := ((masked_density width).eventually_lt_const positive).and (width_le width)
  obtain ⟨N,large⟩ := eventually_atTop.mp both
  filter_upwards [eventually_ge_atTop N] with k nk
  intro clear X lo hi
  have idx : k ≤ scale (k+4) := by
    have a := Nat.lt_two_pow_self (n:=k+4)
    have b := Nat.lt_two_pow_self (n:=2^(k+4))
    unfold scale;omega
  obtain ⟨est,small⟩ := large X ((nk.trans idx).trans lo)
  simpa only [clear_mask clear lo (small.trans hi),outside_empty] using est

theorem power_width {α : ℝ} (bound : α<1/2) :
    Tendsto (fun X : ℕ => (⌊(X:ℝ)^α⌋₊:ℝ)/sqrt X) atTop (𝓝 0) := by
  have dec := (tendsto_rpow_neg_atTop (sub_pos.mpr bound)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dec
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop 1] with X x
    have xp : (0:ℝ)<X := by exact_mod_cast x
    change _ ≤ (X:ℝ)^(-(1/2-α))
    rw [show -(1/2-α)=α-1/2 by ring,rpow_sub xp,←sqrt_eq_rpow]
    exact div_le_div_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le _)) (sqrt_nonneg _)

theorem power_windows {α ε : ℝ} (bound : α<1/2) (positive : 0<ε) :
    ∀ᶠ k in atTop, ¬suspect k → ∀ X : ℕ, scale (k+4) ≤ X → X ≤ scale (k+5) →
      ((badBases ⌊(X:ℝ)^α⌋₊ X).card:ℝ)/X.primeCounting < ε :=
  clear_windows (power_width bound) positive

#print axioms one_omission
#print axioms clear_windows
#print axioms power_width
#print axioms power_windows
end
end CunninghamChain.JonesParameterScales
