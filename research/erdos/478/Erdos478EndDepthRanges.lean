import Erdos478EndPowerCount
import Erdos478SharpEndCutoff

/-! # Relative prime density and both ranges of the two-ended image -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology RationalStarts
open scoped Classical
noncomputable section

/-- At a good prime there is exact equality at small depths, and a bound tending
to zero for the relative excess loss at larger depths. -/
theorem at_good_prime {p : ℕ} (prime : p.Prime) {u b : ℝ}
    (good : ¬Excess (powerCut u) (powerWeight b) p) {H : ℕ}
    (hh : 0<H) (valid : H+1<p) (depth : (H:ℝ)≤(p:ℝ)^u) :
    ((2*H-(endValues p H).card:ℕ):ℝ)*(p:ℝ)^b<H ∧
    ((H:ℝ)≤(p:ℝ)^b → (endValues p H).card=2*H) := by
  let _ : Fact p.Prime := ⟨prime⟩
  let L := 2*H-(endValues p H).card
  have small : (p:ℝ)^b*(L:ℝ)<H := lt_of_not_ge fun h =>
    good ⟨H,hh,valid,Nat.le_floor depth,h⟩
  refine ⟨?_,?_⟩
  · change (L:ℝ)*(p:ℝ)^b<H
    rwa [mul_comm]
  intro extra
  have ub : (endValues p H).card≤2*H := by
    rw [endValues_card hh valid,←marks_card]
    exact card_image_le
  apply le_antisymm ub
  by_contra! lt
  have lower : (1:ℝ)≤L := by exact_mod_cast (show (1:ℕ)≤L by dsimp [L];omega)
  have h := mul_le_mul_of_nonneg_left lower (rpow_nonneg (Nat.cast_nonneg p) b)
  linarith only [extra,h,small]

theorem power_density {u b : ℝ} (hu : 0≤u) (uu : u≤1) (hb : 0≤b) (sub : 2*u+b<1) :
    Tendsto (fun X : ℕ => ((exceptions (powerCut u) (powerWeight b) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  let a := 2*u+b
  have mon : Monotone (powerWeight b) := fun _ _ le =>
    rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) hb
  apply exception_density (cut_mono hu) mon (fun p => rpow_nonneg (Nat.cast_nonneg p) b)
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have xx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
    exact (show 1≤powerCut u X from Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow xx hu))
  · have decay := (isLittleO_log_rpow_atTop (sub_pos.mpr sub)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))
    have lim : Tendsto (fun X : ℕ => 16*(log (X:ℝ)/(X:ℝ)^(1-a))) atTop (𝓝 0) := by
      simpa only [a,Function.comp_def,mul_zero] using decay.const_mul 16
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · filter_upwards [eventually_ge_atTop 2] with X hx
      have xx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
      have nn : 1≤powerCut u X := Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow xx hu)
      have nr : (1:ℝ)≤powerCut u X := by exact_mod_cast nn
      have lg : 0≤log (2*(powerCut u X:ℝ)) := log_nonneg (by linarith)
      unfold cost powerWeight
      positivity
    · filter_upwards [eventually_ge_atTop 2] with X hx
      have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
      have scale := div_le_div_of_nonneg_right (cost_power (b:=b) hu uu hx) xp.le
      apply scale.trans
      apply le_of_eq
      change 16*(X:ℝ)^a*log X/X=16*(log X/(X:ℝ)^(1-a))
      rw [rpow_sub xp, rpow_one]
      field_simp [xp.ne',(rpow_pos_of_pos xp a).ne']
#print axioms at_good_prime
#print axioms power_density
end
end Erdos478.EndWindows
