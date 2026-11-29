import Green33MaskConvolution
import Mathlib.Data.Nat.Squarefree

/-! Rational slopes scaled by a square root force divisibility of the quotient order. -/
namespace Green33PolynomialRigidity
open Finset Green33CoreSpectrum

private theorem sqrt_integral (d:ℕ):IsIntegral ℤ (Real.sqrt (d:ℝ):ℂ):=by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  exact isIntegral_natCast _

/-- Clearing the squarefree denominator is forced by integrality of z². -/
theorem squarefree_rational_value (d:ℕ) (dp:0<d) (sf:Squarefree d) (z:ℂ) (integral:IsIntegral ℤ z)
    (rat:∃ q:ℚ,(Real.sqrt (d:ℝ):ℂ)*z=q) :
    ∃ b:ℤ,z=(Real.sqrt (d:ℝ):ℂ)*b := by
  let s:ℂ:=Real.sqrt (d:ℝ)
  have ss:s^2=(d:ℂ):=by dsimp [s];rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have sn:s≠0:=by dsimp [s];exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast dp : 0<(d:ℝ))).ne'
  obtain ⟨t,eq⟩:=((sqrt_integral d).mul integral).exists_int_iff_exists_rat.mp rat
  change s*z=(t:ℂ) at eq
  have sq:(d:ℂ)*z^2=(t:ℂ)^2:=by rw [←ss,←mul_pow,eq]
  have rational:∃ q:ℚ,z^2=q:=by
    refine ⟨(t:ℚ)^2/d,?_⟩
    push_cast
    exact (eq_div_iff (by exact_mod_cast dp.ne' : (d:ℂ)≠0)).mpr (by rwa [mul_comm])
  obtain ⟨a,za⟩:=(integral.pow 2).exists_int_iff_exists_rat.mp rational
  rw [za] at sq
  have ds:(d:ℤ)∣t^2:=⟨a,by exact_mod_cast sq.symm⟩
  obtain ⟨b,tb⟩:=(Int.squarefree_natCast.mpr sf).isRadical 2 t ds
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ sn
  change s*z=s*(s*b)
  rw [eq,tb,Int.cast_mul,Int.cast_natCast,←ss]
  ring

/-- If every sign-mask amplitude becomes rational after multiplication by
√d, a positive squarefree d divides the order of the quotient. -/
theorem squarefree_dvd_card {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (c:G) (cn:c≠0) (σ:Freq G→ℝ) (sign:∀ j,σ j=1 ∨ σ j= -1)
    (d:ℕ) (dp:0<d) (sf:Squarefree d) (integral:∀ x,IsIntegral ℤ (mask σ x))
    (rat:∀ x,∃ q:ℚ,(Real.sqrt (d:ℝ):ℂ)*mask σ x=q) :
    d∣Fintype.card G := by
  choose b eq using fun x=>squarefree_rational_value d dp sf _ (integral x) (rat x)
  have conv:=mask_convolution σ sign c
  simp only [if_neg cn,zero_sub,mul_neg,mul_one] at conv
  let s:ℂ:=Real.sqrt (d:ℝ)
  have ss:s^2=(d:ℂ):=by dsimp [s];rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have factor (x:G):mask σ x*mask σ (c-x)=(d:ℂ)*((b x:ℂ)*(b (c-x):ℂ)):=by
    rw [eq,eq,←ss];dsimp [s];ring
  simp_rw [factor] at conv
  rw [←mul_sum] at conv
  have id:(d:ℤ)*(∑ x:G,b x*b (c-x))= -(Fintype.card G:ℤ):=by exact_mod_cast conv
  exact Int.natCast_dvd_natCast.mp ⟨-(∑ x:G,b x*b (c-x)),by linarith only [id]⟩

#print axioms squarefree_rational_value
#print axioms squarefree_dvd_card
end Green33PolynomialRigidity
