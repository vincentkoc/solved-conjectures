import Green59SmoothEulerLoss

/-! The normalized logarithmic Euler-product cost at the critical square-root slope. -/
namespace Green59CriticalCutoffCost
open Filter Real Finset Green59WeightedPrimeRootMass Green59SmoothEulerLoss
open scoped Topology

theorem squared_log_decay :
    Tendsto (fun y : ℝ => (1+log y)*log y/sqrt y) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).tendsto_div_nhds_zero
  have u : Tendsto (fun y : ℝ => 1/y^(1/4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have law := (u.add h).mul h
  rw [zero_add,zero_mul] at law
  apply law.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y yp
  change (1/y^(1/4:ℝ)+log y/y^(1/4:ℝ))*(log y/y^(1/4:ℝ))=_
  have sq : sqrt y = (y^(1/4:ℝ))^2 := by
    rw [← rpow_natCast,← rpow_mul yp.le,sqrt_eq_rpow]
    norm_num
  rw [sq]
  ring

theorem limit_cost {t : ℝ} (tp : 0<t) (ts : t<1) (K C E A : ℝ) :
    Tendsto (fun y : ℝ => (E*(2*sqrt (y^t)+(2*K*sqrt y+C)/log (y^t))+
      A*(1+log y))*log y/sqrt y) atTop (𝓝 (2*K*E/t)) := by
  let d := (1-t)/2
  have dp : 0<d := by dsimp [d];linarith
  have low := (isLittleO_log_rpow_atTop dp).tendsto_div_nhds_zero
  have mid : Tendsto (fun y : ℝ => C/sqrt y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have h := ((low.const_mul (2*E)).add (((mid.const_add (2*K)).const_mul (E/t)))).add
    (squared_log_decay.const_mul A)
  have val : 2*E*0+(E/t)*(2*K+0)+A*0 = 2*K*E/t := by ring
  rw [val] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y yp
  have y0 : 0<y := by linarith
  have sy := sqrt_pos.mpr y0
  have ly := log_pos yp
  have yd := rpow_pos_of_pos y0 d
  have z : sqrt (y^t)=sqrt y/y^d := by
    apply (eq_div_iff yd.ne').mpr
    rw [sqrt_eq_rpow,← rpow_mul y0.le,← rpow_add y0,sqrt_eq_rpow]
    dsimp [d]
    ring_nf
  change 2*E*(log y/y^d)+(E/t)*(2*K+C/sqrt y)+A*((1+log y)*log y/sqrt y)=_
  rw [z,log_rpow y0]
  field_simp

theorem eventually_cost {K C t B η : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C)
    (upper : ∀ m : ℕ, Chebyshev.theta m ≤ K*m+C)
    (tp : 0<t) (ts : t<1) (bp : 0 ≤ B) (ep : 0 < η) :
    ∀ᶠ y : ℝ in atTop, let s := 1/2-B/log y
      0 < s ∧ (∑ p ∈ ⌊y⌋₊.primesLE, -log (1-(p:ℝ)^(-s)))*log y/sqrt y
        ≤ 2*K*exp B/t+η := by
  let A := (exp B)^2/(1-cap)
  have a0 : 0 ≤ A := div_nonneg (sq_nonneg _) (sub_nonneg.mpr cap_lt.le)
  have ev := (limit_cost tp ts K C (exp B) A).eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))
  have d : Tendsto (fun y : ℝ => B/log y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  filter_upwards [ev,d.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    eventually_gt_atTop (2:ℝ)] with y cost shrink y2
  have yp : 1<y := by linarith
  have yn := Nat.floor_le (by linarith : 0≤y)
  have zp : 1<y^t := one_lt_rpow yp tp
  have fl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using yp.le)
  have L := finite yp bp rfl (by linarith only [shrink]) yn
  have P := split_mass yn zp kp cp upper
  have ll := log_le_log (by exact_mod_cast ((show 0 < ⌊y⌋₊ by omega)) : (0:ℝ)<⌊y⌋₊) yn
  have add := add_le_add (mul_le_mul_of_nonneg_left P (exp_pos B).le)
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ll) a0)
  have scale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (L.trans add) (log_pos yp).le) (sqrt_nonneg y)
  exact ⟨by linarith only [shrink],scale.trans (le_of_lt cost)⟩

#print axioms Green59CriticalCutoffCost.squared_log_decay
#print axioms Green59CriticalCutoffCost.limit_cost
#print axioms Green59CriticalCutoffCost.eventually_cost
end Green59CriticalCutoffCost
