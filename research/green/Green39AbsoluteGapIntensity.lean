import Green39WeightedGapDamping
import Green39PrimeDirectionTails

/-! # Additive precision in the mean number of gaps at the log-log window -/

open Real Filter Topology Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39DirectionScale Green39CouponWindowScale Green39GapWindowScale
open Green39ProgressionBudgetRegimes Green39PrimeDirectionTails

namespace Green39AbsoluteGapIntensity

theorem shape : Tendsto (fun p : Prime => log (K p)*(p.val/(K p:ℝ)^2-1)) atTop (𝓝 0) := by
  have loss := ((log_loss 1).comp sample_top).const_mul 2
  simp only [pow_one,mul_zero] at loss
  apply squeeze_zero' _ _ loss
  all_goals
    filter_upwards [sample_top.eventually_ge_atTop (1:ℕ)] with p one
    have kp : (0:ℝ)<K p := by exact_mod_cast (show 0<K p by omega)
    have lg : 0≤log (K p) := log_nonneg (by exact_mod_cast one)
  · have lb : (K p:ℝ)^2≤p.val := by exact_mod_cast Nat.sqrt_le' p.val
    exact mul_nonneg lg (sub_nonneg.mpr ((one_le_div (sq_pos_of_pos kp)).mpr lb))
  · have above : p.val≤(K p)^2+2*K p := by
      have h : p.val<(K p+1)^2 := Nat.lt_succ_sqrt' p.val
      nlinarith only [h]
    have num : (p.val:ℝ)≤(K p:ℝ)^2+2*K p := by exact_mod_cast above
    have bd : p.val/(K p:ℝ)^2-1≤2/(K p:ℝ) := by
      rw [sub_le_iff_le_add]
      apply (div_le_iff₀ (sq_pos_of_pos kp)).mpr
      apply num.trans_eq
      field_simp;ring
    exact (mul_le_mul_of_nonneg_left bd lg).trans_eq (by dsimp;ring)

theorem mass (z : ℝ) : Tendsto (fun p : Prime => log (K p)*(p.val*density z (K p)/(K p:ℝ)-1))
      atTop (𝓝 0) := by
  have h := (shape.mul ((adjustment z).comp sample_top)).add ((log_small.comp sample_top).const_mul z)
  simp only [zero_mul,mul_zero,add_zero] at h
  apply h.congr;intro p;dsimp [density,J];ring

theorem exponential {D : Prime → ℝ} (near : Tendsto D atTop (𝓝 0))
    (small : Tendsto (fun p => log (K p)*D p) atTop (𝓝 0)) :
    Tendsto (fun p => log (K p)*(exp (D p)-1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have upper := small.abs.const_mul 2
  simp only [abs_zero,mul_zero] at upper
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ upper
  filter_upwards [near.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1)] with p bd
  simp only [abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le bd) (abs_nonneg _)).trans_eq (by ring)

theorem accurate (c z : ℝ) :
    Tendsto (fun p : Prime => r 1 c z p-exp (-c)*log (K p)) atTop (𝓝 0) := by
  let L := Green39ProgressionBudgetRegimes.level 1 c
  let D := fun p : Prime => (length L (K p):ℝ)*log (1-density z (K p))+L (K p)
  have d : Tendsto D atTop (𝓝 0) := (log_damping (growing 1 c) (ratio 1 c) z).comp sample_top
  have wd : Tendsto (fun p : Prime => log (K p)*D p) atTop (𝓝 0) :=
    (Green39WeightedGapDamping.damping (growing 1 c) (ratio 1 c) z).comp sample_top
  have ed := exponential d wd
  have cont := Real.continuous_exp.continuousAt.tendsto.comp d
  have t := (((mass z).mul cont).add ed).const_mul (exp (-c))
  simp only [exp_zero,zero_mul,add_zero,mul_zero] at t
  apply t.congr'
  filter_upwards [sample_top.eventually (log_top.eventually_gt_atTop (0:ℝ)),
    sample_top.eventually ((density_top z).eventually_lt_const (by norm_num : (0:ℝ)<1)),
    sample_top.eventually_ge_atTop (1:ℕ)] with p lp sp k1
  let k := K p
  change 0<log (k:ℝ) at lp
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by dsimp [k];omega)
  let s := density z k
  let m := length L k
  have qp : 0<1-s := sub_pos.mpr sp
  have level : exp (L k)=(k:ℝ)/log k*exp c := by
    dsimp [L,Green39ProgressionBudgetRegimes.level]
    rw [one_mul,exp_add,exp_sub,exp_log kp,exp_log lp]
  change exp (-c)*(log k*(p.val*s/k-1)*exp ((m:ℝ)*log (1-s)+L k)+log k*(exp ((m:ℝ)*log (1-s)+L k)-1))=
    p.val*(s*(1-s)^m)-exp (-c)*log k
  rw [exp_add,←log_pow,exp_log (pow_pos qp m),level,exp_neg]
  have algebra (b x y j l e : ℝ) (hj : j≠0) (hl : l≠0) (he : e≠0) :
      e⁻¹*(l*(b*x/j-1)*(y*(j/l*e))+l*(y*(j/l*e)-1))=b*(x*y)-e⁻¹*l := by
    field_simp;ring
  exact algebra _ _ _ _ _ _ kp.ne' lp.ne' (exp_pos c).ne'

#print axioms mass
#print axioms accurate

end Green39AbsoluteGapIntensity
