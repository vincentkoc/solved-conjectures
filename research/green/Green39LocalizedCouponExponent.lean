import Green39PrivateCouponScale

/-! # Cost per forced interval at the corrected logarithmic window -/

open Filter Real Green39PackedDeletionRate Green39PrivateCouponScale
open scoped Topology

namespace Green39LocalizedCouponExponent

theorem shifted (k m : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c))
    (j : ℕ) (pos : 1 ≤ j) :
    Tendsto (fun u => ((m u+j*k u-2:ℕ):ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 (c+j)) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have small := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop kt
  have res := (center.add_const (j:ℝ)).sub small
  rw [sub_zero] at res
  apply res.congr'
  filter_upwards [grow.eventually_ge_atTop 2] with u hk
  have enough : 2 ≤ m u+j*k u := by nlinarith
  have nz : (k u:ℝ) ≠ 0 := by exact_mod_cast (show k u ≠ 0 by omega)
  push_cast [Nat.cast_sub enough]
  field_simp
  <;> ring

noncomputable def intensity (c : ℝ) : ℝ := (exp (-(c+1))-exp (-(c+2)))/2

theorem positive (c : ℝ) : 0 < intensity c := by
  unfold intensity
  apply div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)

theorem scale (p k m : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c)) :
    Tendsto (fun u => log (k u)*cost (k u) (p u-k u) (m u+k u-1) (k u)) atTop (𝓝 (intensity c)) := by
  have low := Green39PrivateCouponScale.normalized p k (fun u => m u+1*k u-2) grow sq
    ((grow.eventually_ge_atTop 3).mono fun u h => by omega) (shifted k m grow center 1 (by omega))
  have high := Green39PrivateCouponScale.normalized p k (fun u => m u+2*k u-2) grow sq
    ((grow.eventually_ge_atTop 3).mono fun u h => by omega) (shifted k m grow center 2 (by omega))
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul] at low high
  have lim := (half k grow).mul (low.sub high)
  rw [show (1/2:ℝ)*(exp (-(c+1))-exp (-(c+2)))=intensity c by unfold intensity;ring] at lim
  apply lim.congr'
  filter_upwards [grow.eventually_ge_atTop 3] with u hk
  have nz : (k u:ℝ) ≠ 0 := by exact_mod_cast (show k u ≠ 0 by omega)
  unfold cost
  rw [show m u+k u-1-1=m u+k u-2 by omega,show m u+k u-2+k u=m u+2*k u-2 by omega]
  field_simp
  <;> ring

#print axioms shifted
#print axioms positive
#print axioms scale

end Green39LocalizedCouponExponent
