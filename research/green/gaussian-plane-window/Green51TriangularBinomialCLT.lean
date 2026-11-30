import Green51BinomialExponentialComparison
import Green51CenteredBinomialTransform
import Green51GaussianPhaseRemainder
import Mathlib.Probability.CentralLimitTheorem

/-! # A normal limit for binomial counts with rare marks -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Complex MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

theorem centered_exponential {m : ℕ} (p : Set.Icc (0:ℝ) 1) {s : ℝ}
    (sq : (s:ℝ)^2=(m:ℝ)*(p:ℝ)) (small : (p:ℝ)≤1/2) (t : ℝ) :
    ‖charFun (normalized m p (s^2) s : Measure ℝ) t-
      cexp ((s:ℂ)^2*(cexp (phase t s)-1-phase t s))‖≤4*m*(p:ℝ)^2 := by
  let z := phase t s
  have sC : (m:ℂ)*((p:ℝ):ℂ)=(s:ℂ)^2 := by exact_mod_cast sq.symm
  have unit : ‖cexp z‖=1 := norm_exp_ofReal_mul_I _
  have unit' : ‖cexp (-(s:ℂ)^2*z)‖=1 := by
    have e : -(s:ℂ)^2*z=((-(s^2)*(t/s):ℝ):ℂ)*I := by dsimp [z,phase];push_cast;ring
    rw [e,norm_exp_ofReal_mul_I]
  have exact_exp : cexp ((s:ℂ)^2*(cexp z-1-z)) =
      cexp (-(s:ℂ)^2*z)*cexp ((m:ℂ)*((p:ℝ):ℂ)*(cexp z-1)) := by
    rw [← Complex.exp_add,sC]
    congr 1; ring
  rw [transform,Complex.ofReal_pow]
  change ‖cexp (-(s:ℂ)^2*z)*_ - cexp ((s:ℂ)^2*(cexp z-1-z))‖≤_
  rw [exact_exp,← mul_sub,norm_mul,unit',one_mul]
  exact approximation unit.le p.2.1 small m

theorem phase_limit (t : ℝ) (s : ℕ → ℝ) (grow : Tendsto s atTop atTop) :
    Tendsto (fun n => (s n:ℂ)^2*(cexp (phase t (s n))-1-phase t (s n)))
      atTop (𝓝 (-(t:ℂ)^2/2)) := by
  have lim : Tendsto (fun n => |t|^3/s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [grow.eventually_gt_atTop 0,grow.eventually_ge_atTop |t|,
    lim.eventually (gt_mem_nhds ep)] with n pos room close
  rw [dist_eq_norm,show -(t:ℂ)^2/2= -((t:ℂ)^2/2) by ring,sub_neg_eq_add]
  exact (centered_phase_error t pos room).trans_lt close

noncomputable def normalLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

theorem rare_binomial_limit (m : ℕ → ℕ) (q : ℕ → Set.Icc (0:ℝ) 1) (s : ℕ → ℝ)
    (grow : Tendsto s atTop atTop) (sq : ∀ᶠ n : ℕ in atTop,(s n)^2=(m n:ℝ)*(q n:ℝ))
    (small : ∀ᶠ n : ℕ in atTop,(q n:ℝ)≤1/2)
    (error : Tendsto (fun n => (m n:ℝ)*(q n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => normalized (m n) (q n) ((s n)^2) (s n)) atTop (𝓝 normalLaw) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have approx := Complex.continuous_exp.continuousAt.tendsto.comp (phase_limit t s grow)
  have decay := error.const_mul (4:ℝ)
  rw [mul_zero] at decay
  have eq : charFun (normalLaw : Measure ℝ) t = cexp (-(t:ℂ)^2/2) := by
    simp [normalLaw,charFun_gaussianReal,neg_div]
  rw [eq]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have half : 0<ε/2 := by positivity
  filter_upwards [sq,small,decay.eventually (gt_mem_nhds half),
    Metric.tendsto_nhds.mp approx (ε/2) half] with n sq low err near
  have dev := centered_exponential (q n) sq low t
  change 4*((m n:ℝ)*(q n:ℝ)^2)<ε/2 at err
  have far : ‖charFun (normalized (m n) (q n) ((s n)^2) (s n) : Measure ℝ) t-
      cexp ((s n:ℂ)^2*(cexp (phase t (s n))-1-phase t (s n)))‖<ε/2 := dev.trans_lt (by linarith)
  calc
    _ ≤ dist _ (cexp ((s n:ℂ)^2*(cexp (phase t (s n))-1-phase t (s n))))+
        dist (cexp ((s n:ℂ)^2*(cexp (phase t (s n))-1-phase t (s n)))) _ := dist_triangle ..
    _ < ε := by
      change dist (cexp ((s n:ℂ)^2*(cexp (phase t (s n))-1-phase t (s n)))) (cexp (-(t:ℂ)^2/2))<ε/2 at near
      rw [←dist_eq_norm] at far
      linarith only [far,near]

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.centered_exponential
#print axioms Green51GaussianPlaneWindow.phase_limit
#print axioms Green51GaussianPlaneWindow.rare_binomial_limit
