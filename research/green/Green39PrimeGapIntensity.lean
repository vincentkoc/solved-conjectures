import Green39GapWindowScale
import Green39PrimeAffineThreshold

/-! # The mean number of long gaps on Green's prime square-root slice -/

open Real Filter Topology Green39PrimeAffineThreshold Green39AdaptiveAffineHoles
open Green39DirectionScale Green39CouponWindowScale Green39GapWindowScale

namespace Green39PrimeGapIntensity

def K (p : Prime) : ℕ := p.val.sqrt
def J (p : Prime) : ℕ := cutoff (K p)

theorem sample_top : Tendsto K atTop atTop := sqrt_top.comp prime_order_top
theorem cutoff_top : Tendsto J atTop atTop := top.comp sample_top

noncomputable def intensity (L : ℕ → ℝ) (z : ℝ) (p : Prime) : ℝ :=
  let k := K p
  let s := density z k
  p.val*(s*(1-s)^(length L k))

theorem modulus_ratio : Tendsto (fun p : Prime => (p.val:ℝ)/(K p:ℝ)^2) atTop (𝓝 1) := by
  have kt := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ)) kt
  have ub := ((tendsto_const_nhds (x:=(1:ℝ))).add inv).pow 2
  simp only [add_zero,one_pow] at ub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub _ _
  all_goals
    filter_upwards [sample_top.eventually_ge_atTop (1:ℕ)] with p k1
    have kp : 0<(K p:ℝ) := by exact_mod_cast (show 0<K p by omega)
  · apply (le_div_iff₀ (sq_pos_of_pos kp)).mpr
    simpa only [one_mul] using (show (K p:ℝ)^2≤p.val by exact_mod_cast Nat.sqrt_le' p.val)
  · have bound : (p.val:ℝ) ≤ ((K p:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' p.val).le
    exact ((div_le_div_of_nonneg_right bound (sq_nonneg _))).trans_eq (by dsimp;field_simp)

theorem mass_ratio (z : ℝ) :
    Tendsto (fun p : Prime => p.val*density z (K p)/(K p:ℝ)) atTop (𝓝 1) := by
  have h := modulus_ratio.mul ((adjustment z).comp sample_top)
  simp only [mul_one] at h
  apply h.congr;intro p
  change (p.val:ℝ)/(K p:ℝ)^2*(1+z/cutoff (K p))=_
  dsimp [density];ring

theorem relative {L : ℕ → ℝ} (up : Tendsto L atTop atTop)
    (scale : Tendsto (fun k : ℕ => L k/log k) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun p : Prime => intensity L z p/((K p:ℝ)*exp (-L (K p)))) atTop (𝓝 1) := by
  have h := (Real.continuous_exp.continuousAt.tendsto.comp (log_damping up scale z)).comp sample_top
  have mult := (mass_ratio z).mul h
  simp only [Function.comp_def,exp_zero,mul_one] at mult
  apply mult.congr'
  filter_upwards [sample_top.eventually ((density_top z).eventually_lt_const (by norm_num : (0:ℝ)<1))] with p tiny
  let k := K p
  let s := density z k
  let m := length L k
  have qp : 0<1-s := sub_pos.mpr tiny
  change ((p.val:ℝ)*s/k)*exp ((m:ℝ)*log (1-s)+L k)=(p.val:ℝ)*(s*(1-s)^m)/((k:ℝ)*exp (-L k))
  rw [exp_add,←Real.log_pow,exp_log (pow_pos qp m),exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

#print axioms modulus_ratio
#print axioms relative

end Green39PrimeGapIntensity
