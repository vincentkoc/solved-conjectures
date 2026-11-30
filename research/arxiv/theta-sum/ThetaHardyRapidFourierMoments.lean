import ThetaHardyStretchedDecay
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Stretched exponential decay gives every integrable Fourier moment of a finite real measure. -/
noncomputable section
open MeasureTheory Real Asymptotics Filter
namespace Arxiv.«2501.03234».ThetaHardyRapidFourierMoments

lemma power_bound {a c K : ℝ} (ha : 0<a) (hc : 0<c) (hK : 0<K) :
    ∀ᶠ t : ℝ in atTop, exp (-c*(t^a/log t))≤t^(-K) := by
  have L := isLittleO_log_rpow_atTop (half_pos ha)
  filter_upwards [L.bound zero_lt_one,L.bound (div_pos hc hK),eventually_gt_atTop (1:ℝ)] with t h1 h2 ht
  have tp : 0<t := by linarith
  have lp := log_pos ht
  have nn : 0≤t^(a/2) := rpow_nonneg tp.le _
  rw [Real.norm_eq_abs,abs_of_pos lp,Real.norm_eq_abs,abs_of_nonneg nn,one_mul] at h1
  rw [Real.norm_eq_abs,abs_of_pos lp,Real.norm_eq_abs,abs_of_nonneg nn] at h2
  have p := mul_le_mul h1 h2 lp.le nn
  have eq : t^(a/2)*(c/K*t^(a/2))=c/K*t^a := by
    calc _ = c/K*(t^(a/2)*t^(a/2)) := by ring
         _ = _ := by rw [←rpow_add tp,add_halves]
  rw [eq] at p
  rw [rpow_def_of_pos tp (-K)]
  apply exp_le_exp.mpr
  have large : K*(log t*log t)≤c*t^a := by
    have v := mul_le_mul_of_nonneg_left p hK.le
    calc _ ≤ _ := v
         _ = _ := by field_simp
  have q := (le_div_iff₀ lp).mpr (show (K*log t)*log t≤c*t^a by linarith only [large])
  rw [mul_div_assoc] at q
  linarith only [q]

theorem integrable_moments (μ : Measure ℝ) [IsFiniteMeasure μ] {a c k : ℝ}
    (ha : 0<a) (hc : 0<c) (hk : 0<k)
    (H : ∀ᶠ t : ℝ in atTop, ‖charFun μ t‖≤exp (-c*(t^a/log t))) (n : ℕ) :
    Integrable (fun x : ℝ => ‖x‖^n*‖charFun μ (k*x)‖) := by
  let N := (n:ℝ)+2
  have Np : 0<N := by dsimp [N];positivity
  have T := tendsto_id.const_mul_atTop hk
  let f (x : ℝ) := ‖x‖^n*‖charFun μ (k*x)‖
  have cont : Continuous f := by
    dsimp only [f]; exact (continuous_norm.pow n).mul (((continuous_charFun (μ:=μ)).comp (continuous_const.mul continuous_id)).norm)
  apply cont.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant (g:=fun x : ℝ => x^(-2:ℝ))
  · apply Eventually.of_forall;intro x
    simp only [Function.comp_apply,f,norm_neg,mul_neg,charFun_neg,Complex.norm_conj]
  · apply isBigO_iff.mpr
    refine ⟨k^(-N),?_⟩
    filter_upwards [T.eventually H,T.eventually (power_bound ha hc Np),eventually_gt_atTop (0:ℝ)] with x h h' xp
    have rhs := mul_le_mul_of_nonneg_left (h.trans h') (pow_nonneg xp.le n)
    simp only [f,Real.norm_eq_abs,abs_of_pos xp,abs_of_nonneg (mul_nonneg (pow_nonneg xp.le n) (norm_nonneg _)),
      abs_of_nonneg (rpow_nonneg xp.le _)]
    apply rhs.trans_eq
    change x^n*(k*x)^(-N)=_
    rw [mul_rpow hk.le xp.le,←rpow_natCast]
    calc x^(n:ℝ)*(k^(-N)*x^(-N)) = k^(-N)*(x^(n:ℝ)*x^(-N)) := by ring
         _ = _ := by rw [←rpow_add xp];congr 2;dsimp [N];ring
  · exact integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)

#print axioms power_bound
#print axioms integrable_moments
end Arxiv.«2501.03234».ThetaHardyRapidFourierMoments
