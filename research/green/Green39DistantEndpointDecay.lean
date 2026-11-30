import Green39PuncturePoissonScaling

/-! # The opposite endpoint is negligible after reflecting a single hole -/

open Real Filter Green39TrimmedTupleBounds Green39PuncturePoissonScaling
open scoped Topology

namespace Green39DistantEndpointDecay

theorem far (k n m t : ℕ → ℕ) {lam β : ℝ} (grow : Tendsto k atTop atTop)
    (inside : ∀ᶠ u in atTop, t u < m u) (near : ∀ᶠ u in atTop, 2*t u ≤ m u-1)
    (base : Tendsto (fun u => decay (k u) (n u)) atTop (𝓝 1))
    (full : Tendsto (fun u => (k u:ℝ)*decay (k u) (n u)^(m u)) atTop (𝓝 lam))
    (depth : Tendsto (fun u => decay (k u) (n u)^(t u)) atTop (𝓝 β)) :
    Tendsto (fun u => decay (k u) (n u)^(m u-t u-1)) atTop (𝓝 0) := by
  let r := fun u => decay (k u) (n u)
  have edge := (key_limit k n m t (inside.mono fun u h => by omega) base full depth).1
  have top : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have van : Tendsto (fun u => r u^(m u-1)) atTop (𝓝 0) := by
    apply (edge.div_atTop top).congr'
    filter_upwards [grow.eventually_ge_atTop 1] with u hu
    have kp : (k u:ℝ)≠0 := by exact_mod_cast (show k u≠0 by omega)
    change (k u:ℝ)*r u^(m u-1)/k u=_
    field_simp
  have upper := Real.continuous_sqrt.continuousAt.tendsto.comp van
  rw [sqrt_zero] at upper
  have rp (u) : 0 ≤ r u := (exp_pos _).le
  apply squeeze_zero' (Eventually.of_forall fun u => pow_nonneg (rp u) _) _ upper
  filter_upwards [inside,near] with u hm ht
  have r1 : r u ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have power : (r u^(m u-t u-1))^2 ≤ r u^(m u-1) := by
    rw [←pow_mul]
    apply pow_le_pow_of_le_one (rp u) r1
    omega
  exact (le_sqrt (pow_nonneg (rp u) _) (pow_nonneg (rp u) _)).mpr power

#print axioms far

end Green39DistantEndpointDecay
