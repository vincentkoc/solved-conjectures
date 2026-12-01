import FormalConjectures.GreensOpenProblems.«42»
import Green42RealRadialTransform

/-! Transport the canonical one-dimensional Cohn–Elkies hypotheses and normalization. -/

open MeasureTheory Set Green42RealRadialTransform
open scoped FourierTransform Topology Interval

namespace Green42AffineKernelChart

abbrev Line := EuclideanSpace ℝ (Fin 1)

noncomputable def chart : ℝ ≃ₗᵢ[ℝ] Line := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

noncomputable def pull (f : Line → ℝ) (x : ℝ) : ℝ := f (chart x)

theorem density_chart (f : Line → ℝ) (w : ℝ) : density (pull f) w=Green42.fHat f (chart w) :=
  congrArg Complex.re (Real.fourier_comp_linearIsometry chart (fun x => (f x:ℂ)) w)

theorem integrable_decay {g : ℝ → ℂ} (hg : Continuous g) {C d : ℝ} (hd : 0<d)
    (decay : ∀ x, ‖g x‖ ≤ C/(1+‖x‖)^(1+d)) : Integrable g := by
  have maj := (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=1+d) (by simpa using hd)).const_mul C
  apply maj.mono' hg.aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖),div_eq_mul_inv] using decay x

theorem inputs {f : Line → ℝ} (h : Green42.SatisfiesCohnElkiesScheme f) :
    Continuous (pull f) ∧ (pull f).Even ∧ Integrable (complexify (pull f)) ∧
      Integrable (𝓕 (complexify (pull f))) ∧ ∀ w, 0 ≤ density (pull f) w := by
  obtain ⟨⟨cont,C,_,d,hd,decay,decayF⟩,rad,_,freq,_,_⟩ := h
  have pc : Continuous (pull f) := cont.comp chart.continuous
  have even : (pull f).Even := by
    intro x
    exact rad _ _ (by simp)
  have fi : Integrable (complexify (pull f)) := by
    apply integrable_decay (Complex.continuous_ofReal.comp pc) hd
    intro x
    simpa [complexify,pull,chart.norm_map,Real.norm_eq_abs] using decay (chart x)
  have cf : Continuous (𝓕 (complexify (pull f))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ fi
  refine ⟨pc,even,fi,integrable_decay (C:=C) cf hd ?_,fun w => by rw [density_chart]; exact freq _⟩
  intro w
  rw [← transform_real _ even w,density_chart]
  simpa [Real.norm_eq_abs] using decayF (chart w)

theorem half_integral (g : ℝ → ℝ) (hg : Continuous g) (even : g.Even)
    (support : ∀ x, 2 ≤ |x| → g x=0) :
    (∫ x in (0:ℝ)..2,g x)=density g 0/2 := by
  have hzero : density g 0=∫ x,g x := by
    simp [density,transform,phase]
    exact congrArg Complex.re (integral_ofReal (𝕜:=ℂ) (f:=g))
  have whole : (∫ x in (-2:ℝ)..2,g x)=∫ x,g x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply support
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at hx
    rcases hx with h|h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · exact h.le.trans (le_abs_self _)
  have reflect : (∫ x in (-2:ℝ)..0,g x) = ∫ x in (0:ℝ)..2,g x := by
    have r := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=2) g
    rw [show (fun x => g (-x))=g from funext even] at r
    simpa using r.symm
  have a := intervalIntegral.integral_add_adjacent_intervals (f:=g) (μ:=volume) (a:=(-2:ℝ)) (b:=0) (c:=2)
    (hg.intervalIntegrable ..) (hg.intervalIntegrable ..)
  rw [whole,reflect] at a
  linarith

end Green42AffineKernelChart
