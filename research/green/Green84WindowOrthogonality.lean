import Green84OddLagEnvelope

/-! Half-turn symmetry gives the exact variance of a signed cosine plus the absolute sine window. -/

open Finset Complex MeasureTheory Green84UnitCharacters Green84PairedSpectrum
open Green84OddLagEnvelope Green84ParityCovariance
open scoped ComplexConjugate

namespace Green84WindowOrthogonality

noncomputable def cosine (D : Finset ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ := (poly D b x).re

noncomputable def sine (D : Finset ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ := (poly D b x).im

noncomputable def kernel (D : Finset ℕ) (b : ℕ → ℝ) (ε x : ℝ) : ℝ :=
  ε*cosine D b x+|sine D b x|

theorem cosine_sum (D : Finset ℕ) (b : ℕ → ℝ) (x : ℝ) :
    cosine D b x=∑ d ∈ D,b d*(wave d x).re := by simp [cosine,poly,Complex.re_sum]

theorem sine_sum (D : Finset ℕ) (b : ℕ → ℝ) (x : ℝ) :
    sine D b x=∑ d ∈ D,b d*(wave d x).im := by simp [sine,poly,Complex.im_sum]

theorem cos_cont (D : Finset ℕ) (b : ℕ → ℝ) : Continuous (cosine D b) :=
  Complex.continuous_re.comp (continuous_poly D b)

theorem sin_cont (D : Finset ℕ) (b : ℕ → ℝ) : Continuous (sine D b) :=
  Complex.continuous_im.comp (continuous_poly D b)

theorem kernel_cont (D : Finset ℕ) (b : ℕ → ℝ) (ε : ℝ) : Continuous (kernel D b ε) :=
  (continuous_const.mul (cos_cont D b)).add (sin_cont D b).abs

theorem odd_half (D : Finset ℕ) (b : ℕ → ℝ) (h : ∀ d∈D,Odd d) (x : ℝ) :
    poly D b (x+1/2)= -poly D b x := by
  rw [half]
  unfold poly
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun d hd => by simp [Green84SignedLagSections.twist,(h d hd).neg_one_pow])

theorem cos_half (D : Finset ℕ) (b : ℕ → ℝ) (h : ∀ d∈D,Odd d) (x : ℝ) :
    cosine D b (x+1/2)= -cosine D b x := by simp only [cosine,odd_half D b h,Complex.neg_re]

theorem sin_half (D : Finset ℕ) (b : ℕ → ℝ) (h : ∀ d∈D,Odd d) (x : ℝ) :
    sine D b (x+1/2)= -sine D b x := by simp only [sine,odd_half D b h,Complex.neg_im]

theorem shift (F : ℝ → ℝ) (h : Function.Periodic F 1) (t : ℝ) :
    mean (fun x => F (x+t))=mean F := by
  unfold mean
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using h.intervalIntegral_add_eq t 0

theorem half_mean_zero (F : ℝ → ℝ) (h : ∀ x, F (x+1/2)= -F x) : mean F=0 := by
  have per : Function.Periodic F 1 := fun x => by
    rw [show x+1=x+1/2+1/2 by ring,h,h,neg_neg]
  have sh := shift F per (1/2)
  rw [show (fun x => F (x+1/2))=fun x => -F x from funext h] at sh
  change (∫ x in (0:ℝ)..1,-F x)=mean F at sh
  rw [intervalIntegral.integral_neg] at sh
  change -mean F=mean F at sh
  linarith

theorem kernel_mean (D : Finset ℕ) (b : ℕ → ℝ) (h : ∀ d∈D,Odd d) (ε : ℝ) :
    mean (kernel D b ε)=mean (fun x => |sine D b x|) := by
  unfold kernel
  have c : Continuous (fun x => ε*cosine D b x) := continuous_const.mul (cos_cont D b)
  rw [mean_add _ _ c (sin_cont D b).abs,mean_mul,
    half_mean_zero _ (cos_half D b h),mul_zero,zero_add]

theorem kernel_energy (D : Finset ℕ) (b : ℕ → ℝ) (h : ∀ d∈D,Odd d) (ε : ℝ) (he : ε^2=1) :
    mean (fun x => (kernel D b ε x)^2)=∑ d ∈ D,(b d)^2 := by
  have zero := half_mean_zero (fun x => cosine D b x*|sine D b x|) (fun x => by
    rw [cos_half D b h,sin_half D b h,abs_neg,neg_mul])
  have eq : (fun x => (kernel D b ε x)^2)=fun x =>
      power D b x+(2*ε)*(cosine D b x*|sine D b x|) := by
    ext x
    have norm := Complex.sq_norm (poly D b x)
    rw [Complex.normSq_apply] at norm
    unfold kernel cosine sine power
    nlinarith [congrArg (fun e : ℝ => e*((poly D b x).re)^2) he,sq_abs ((poly D b x).im)]
  have c : Continuous (fun x => (2*ε)*(cosine D b x*|sine D b x|)) :=
    continuous_const.mul ((cos_cont D b).mul (sin_cont D b).abs)
  rw [eq,mean_add _ _ (power_cont D b) c,
    mean_mul,zero,mul_zero,add_zero,energy]

end Green84WindowOrthogonality
