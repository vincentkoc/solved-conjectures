import ThetaHardyFourierDecay
import ThetaHardyPowerPrimeLaw
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.PSeries

/-! Square-summability of Fourier samples of the actual limiting prime measure. -/
noncomputable section
open MeasureTheory Real Filter
namespace Arxiv.«2501.03234».ThetaHardyLawFourierSamples
open ThetaHardyHaarFrequency ThetaHardyPrimeDamping ThetaHardyPowerPrimeLaw ThetaPrimeLaw
open ThetaHardyPowerFunction ThetaProfiniteUnits

def law {d : ℝ} (hd : 0<d) : Measure ℝ := (haarLaw (markL1 hd)).toMeasure

theorem canonical {d : ℝ} (hd : 0<d) (t : ℝ) : charFun (law hd) t=frequency d t := by
  rw [charFun_apply_real]
  change (∫ x, Complex.exp ((t:ℂ)*x*Complex.I) ∂(haar.map (fun x => markL1 hd x)))=_
  rw [integral_map (Lp.aestronglyMeasurable (markL1 hd)).aemeasurable
    (f:=fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [(markIntegrable hd).coeFn_toL1] with x eq
  change markL1 hd x=mark d x at eq
  simp only [Function.comp_apply,eq,wave,Complex.ofReal_mul]

lemma power {d : ℝ} (hd : 0<d) : ∃ A : ℝ,0<A ∧ ∀ᶠ t : ℝ in atTop,
    ‖charFun (law hd) t‖≤A*t^(-3/4:ℝ) := by
  obtain ⟨C,hC,H⟩ := ThetaHardyFourierDecay.decay hd
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [H,(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound zero_lt_one,
    eventually_ge_atTop (1:ℝ)] with t cap hl ht
  have tp : 0<t := by linarith
  have u : 1≤t^(1/8:ℝ) := one_le_rpow ht (by norm_num)
  have L : log t≤t^(1/8:ℝ) := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg tp.le _),one_mul] using hl)
  have hh : (1+log t)^2≤(2*t^(1/8:ℝ))^2 :=
    pow_le_pow_left₀ (by linarith only [log_nonneg ht]) (by linarith only [L,u]) _
  rw [canonical]
  apply cap.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) tp.le).trans_eq ?_)
  rw [mul_pow,←rpow_mul_natCast tp.le,show (-3/4:ℝ)=1/8*(2:ℕ)-1 by norm_num,rpow_sub_one tp.ne']
  ring

theorem samples {d c : ℝ} (hd : 0<d) (hc : 0<c) :
    Summable (fun n : ℤ => ‖charFun (law hd) (c*n)‖^2) := by
  obtain ⟨A,hA,H⟩ := power hd
  have T := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc
  have s : Summable (fun n : ℕ => (A*c^(-3/4:ℝ))^2*(n:ℝ)^(-3/2:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  have pos : Summable (fun n : ℕ => ‖charFun (law hd) (c*n)‖^2) := by
    apply Summable.of_norm_bounded_eventually s
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [T.eventually H] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq
    rw [mul_rpow hc.le (Nat.cast_nonneg _),mul_pow,mul_pow,mul_pow,←rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
    ring
  apply Summable.of_nat_of_neg
  · exact_mod_cast pos
  · simpa only [Int.cast_neg,Int.cast_natCast,mul_neg,charFun_neg,Complex.norm_conj] using pos

#print axioms canonical
#print axioms samples
end Arxiv.«2501.03234».ThetaHardyLawFourierSamples
