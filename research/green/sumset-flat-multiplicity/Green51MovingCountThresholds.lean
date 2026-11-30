import Green51BoundedCountDisplacements

/-! # Gaussian vacancy counts at a moving standard deviation offset -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Filter Real Green51FixedCodimensionFlats Green51GaussianPlaneWindow Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Topology

theorem shifted_count {V L c : ℕ → ℝ} (pos : ∀ n,0< V n) (g : Tendsto V atTop atTop)
    {x z : ℝ} (h : Tendsto (fun n => (L n-V n)/sqrt (V n)) atTop (𝓝 x))
    (cut : Tendsto (fun n => (c n-V n)/sqrt (V n)) atTop (𝓝 z)) :
    Tendsto (fun n => ((sqrt (L n))^2-c n)/sqrt (L n)) atTop (𝓝 (x-z)) := by
  obtain ⟨rel,grow⟩ := center_grows pos g h
  have ratio := Real.continuous_sqrt.continuousAt.tendsto.comp rel
  rw [sqrt_one] at ratio
  have both := (h.sub cut).div ratio (by norm_num : (1:ℝ)≠0)
  rw [div_one] at both
  apply both.congr'
  filter_upwards [grow.eventually_gt_atTop 0] with n lp
  have vs := (sqrt_pos.mpr (pos n)).ne'
  have ls := (sqrt_pos.mpr lp).ne'
  change ((L n-V n)/sqrt (V n)-(c n-V n)/sqrt (V n))/sqrt (L n/V n)=_
  rw [sq_sqrt lp.le,sqrt_div lp.le]
  field_simp
  ring

theorem below_moving (p : ℕ → Set.Icc (0:ℝ) 1) (c : ℕ → ℕ) (V : ℕ → ℝ)
    (pos : ∀ n,0< V n) (g : Tendsto V atTop atTop) {x z : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-V n)/sqrt (V n)) atTop (𝓝 x))
    (cut : Tendsto (fun n => ((c n:ℝ)-V n)/sqrt (V n)) atTop (𝓝 z))
    (small : ∀ᶠ n : ℕ in atTop,(mark n (p n):ℝ)≤1/2)
    (err : Tendsto (fun n : ℕ => ((sites n).card:ℝ)*(mark n (p n):ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => below (vacancy n (p n)) n (c n)) atTop (𝓝 (normalCDF (z-x))) := by
  let s (n : ℕ) := sqrt (hole_mean n (p n))
  have grows := (center_grows pos g center).2
  have big : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp grows
  have sq : ∀ᶠ n : ℕ in atTop,(s n)^2=((sites n).card:ℝ)*(mark n (p n):ℝ) := by
    filter_upwards [grows.eventually_ge_atTop 0] with n nn
    exact sq_sqrt nn
  have sh := shifted_count pos g center cut
  have weak := shifted_limit (fun n => (sites n).card) (fun n => mark n (p n)) s (fun n => (c n:ℝ)) big sq small err sh
  rw [show z-x= -(x-z) by ring]
  apply (cutoff_limit weak).congr'
  filter_upwards [big.eventually_gt_atTop 0] with n nn
  exact at_cut n (c n) (mark n (p n)) nn

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.shifted_count
#print axioms Green51FlatMultiplicityLaw.below_moving
