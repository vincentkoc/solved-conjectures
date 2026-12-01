import Green84PairedSpectrum
import Green84ParityCovariance

/-! Extract the ordinary cosine lag and the parity-twisted sine lag from the two spectra. -/

open Finset Green84UnitCharacters Green84SignedLagSections Green84PairedSpectrum
open Green84ParityCovariance MeasureTheory Complex
open scoped ComplexConjugate

namespace Green84OddLagEnvelope

noncomputable def power (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ‖poly s a x‖^2

noncomputable def cross (s : Finset ℕ) (a b : ℕ → ℝ) (x : ℝ) : ℂ := poly s a x*conj (poly s b x)

theorem power_cont (s : Finset ℕ) (a : ℕ → ℝ) : Continuous (power s a) :=
  (continuous_poly s a).norm.pow 2

theorem cross_cont (s : Finset ℕ) (a b : ℕ → ℝ) : Continuous (cross s a b) :=
  (continuous_poly s a).mul (Complex.continuous_conj.comp (continuous_poly s b))

theorem cross_self (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : cross s a a x=(power s a x:ℂ) := by
  simp only [cross,power,Complex.mul_conj',Complex.ofReal_pow]

theorem mean_re (F : ℝ → ℂ) (hf : Continuous F) :
    mean (fun x => (F x).re)=(∫ x in (0:ℝ)..1,F x).re := by
  unfold mean
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact integral_re (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem read_lag (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ) :
    mean (fun x => (wave d x).re*(cross s a b x).re+(wave d x).im*(cross s a b x).im)=lag s a b d := by
  have ht := congrArg Complex.re (extract s a b d)
  have hf : Continuous (fun x => wave (-(d:ℤ)) x*cross s a b x) := (wave_cont _).mul (cross_cont _ _ _)
  have h := mean_re _ hf
  rw [show (∫ x in (0:ℝ)..1,wave (-(d:ℤ)) x*cross s a b x).re=lag s a b d from ht] at h
  simpa only [← wave_conj,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add] using h

theorem ordinary (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    mean (fun x => (wave d x).re*power s a x)=lag s a a d := by
  simpa only [cross_self,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero] using read_lag s a a d

theorem energy (s : Finset ℕ) (a : ℕ → ℝ) : mean (power s a)=∑ i ∈ s, (a i)^2 := by
  simpa only [Nat.cast_zero,wave_zero,Complex.one_re,one_mul,zero] using ordinary s a 0

theorem twisted (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) (hd : Odd d) :
    mean (fun x => (wave d x).im*(cross s a (twist a) x).im)=lag s a (twist a) d := by
  let b := twist a
  have c (x : ℝ) : cross s b a x=conj (cross s a b x) := by simp [cross,map_mul,mul_comm]
  have f := read_lag s a b d
  have g := read_lag s b a d
  rw [show lag s b a d= -lag s a b d by rw [show b=twist a from rfl,swap_twist,hd.neg_one_pow,neg_one_mul]] at g
  simp only [c,Complex.conj_re,Complex.conj_im,mul_neg,← sub_eq_add_neg] at g
  have ca : Continuous (fun x => (wave d x).re*(cross s a b x).re) := (Complex.continuous_re.comp (wave_cont (d:ℤ))).mul (Complex.continuous_re.comp (cross_cont s a b))
  have cb : Continuous (fun x => (wave d x).im*(cross s a b x).im) := (Complex.continuous_im.comp (wave_cont (d:ℤ))).mul (Complex.continuous_im.comp (cross_cont s a b))
  rw [mean_add _ _ ca cb] at f
  rw [mean_sub _ _ ca cb] at g
  change mean (fun x => (wave d x).im*(cross s a b x).im)=lag s a b d
  linarith only [f,g]

theorem cross_bound (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    |(cross s a (twist a) x).im| ≤ (power s a x+power s a (x+1/2))/2 := by
  rw [power,power,half]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [cross,norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖poly s a x‖-‖poly s (twist a) x‖)]

end Green84OddLagEnvelope
