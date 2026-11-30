import Green51AspectRatioOccupancy
import Green51GraphCovarianceLimits

/-! # A positive limiting variance constant at every positive finite aspect ratio -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51GraphDoubleCovariance

noncomputable def variance_constant (c : ℝ) :=
  let p := Real.exp (-(c/2))
  c⁻¹*(p*(1-p)+p^2*(-(c/2)))+p^2*(c/4)

theorem constant_pos {c : ℝ} (hc : 0<c) : 0<variance_constant c := by
  let p := Real.exp (-(c/2))
  have pos : 0<p := Real.exp_pos _
  have eq : p*Real.exp (c/2)=1 := by dsimp [p];rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have e := Real.add_one_lt_exp (show c/2≠0 by linarith)
  have h := mul_lt_mul_of_pos_left e (sq_pos_of_pos pos)
  have pc : p^2*Real.exp (c/2)=p := by linear_combination p*eq
  have good : 0<p*(1-p)+p^2*(-(c/2)) := by nlinarith only [h,pc]
  exact add_pos (mul_pos (inv_pos.mpr hc) good) (mul_pos (sq_pos_of_pos pos) (by positivity))

theorem aspect_limit {s q : ℕ→ℝ} {r : ℕ→ℕ} {c : ℝ} (hc : 0<c) (gs : Tendsto s atTop atTop)
    (gq : Tendsto q atTop atTop) (shape : ∀ᶠ i : ℕ in atTop, s i=4*(r i:ℝ))
    (aspect : Tendsto (fun i => s i/q i) atTop (𝓝 c)) :
    Tendsto (fun i => normalized_variance (s i) (q i) (one_miss (q i) (r i))
      (same_miss (q i) (r i)) (cross_miss (q i) (r i))) atTop (𝓝 (variance_constant c)) := by
  have mass : Tendsto (fun i => (r i:ℝ)/q i) atTop (𝓝 (c/4)) := by
    apply (aspect.div_const 4).congr'
    filter_upwards [shape] with i h
    change s i/q i/4=_
    rw [h];ring
  have inv := aspect.inv₀ hc.ne'
  have inv' : Tendsto (fun i => q i/s i) atTop (𝓝 c⁻¹) := by simpa only [Pi.inv_apply,inv_div] using inv
  have lim := covariance_limit gs gq inv' mass (one_aspect gq mass)
  have eq : -2*(c/4)= -(c/2) := by ring
  simpa only [variance_constant,eq] using lim

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.variance_constant
#print axioms Green51GraphDoubleCovariance.constant_pos
#print axioms Green51GraphDoubleCovariance.aspect_limit
