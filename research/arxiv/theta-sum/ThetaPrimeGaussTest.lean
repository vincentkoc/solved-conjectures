import ThetaOddCharacterMean
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Bounded additive tests from the inverse Fourier transform of the Gauss phase. -/
namespace Arxiv.«2501.03234».ThetaPrimeGaussTest
open Finset Complex DirichletCharacter ThetaOddCharacterMean
open scoped ZMod
noncomputable section
variable {q : ℕ} [NeZero q]

theorem transform (a : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q,χ (a:ZMod q)⁻¹*gaussSum χ ZMod.stdAddChar=
      q.totient*ZMod.stdAddChar (a:ZMod q) := by
  classical
  simp only [gaussSum,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,sum_char_inv_mul_char_eq ℂ a.isUnit,ite_mul,zero_mul]
  simp

theorem odd (a : (ZMod q)ˣ) :
    2*(∑ χ∈oddChars q,χ (a:ZMod q)⁻¹*gaussSum χ ZMod.stdAddChar)=
    (q.totient:ℂ)*(ZMod.stdAddChar (a:ZMod q)-ZMod.stdAddChar (-(a:ZMod q))) := by
  classical
  have H (χ : DirichletCharacter ℂ q) :
      2*(if χ.Odd then χ (a:ZMod q)⁻¹*gaussSum χ ZMod.stdAddChar else 0)=
      χ (a:ZMod q)⁻¹*gaussSum χ ZMod.stdAddChar-χ ((-a: (ZMod q)ˣ):ZMod q)⁻¹*gaussSum χ ZMod.stdAddChar := by
    have neg : ((-a:(ZMod q)ˣ):ZMod q)⁻¹= -(a:ZMod q)⁻¹ := by rw [ZMod.inv_coe_unit,ZMod.inv_coe_unit];rfl
    rcases χ.even_or_odd with h|h
    · simp only [if_neg h.not_odd,neg,h.eval_neg];ring
    · simp only [if_pos h,neg,h.eval_neg];ring
  rw [oddChars,sum_filter,mul_sum]
  rw [sum_congr rfl (fun χ _ => H χ),sum_sub_distrib,transform,transform,Units.val_neg,mul_sub]

theorem bound (a : (ZMod q)ˣ) :
    ‖∑ χ∈oddChars q,χ (a:ZMod q)⁻¹*gaussSum χ ZMod.stdAddChar‖ ≤ q.totient := by
  have H := congrArg norm (odd a)
  simp only [norm_mul,norm_ofNat,norm_natCast] at H
  have T := norm_sub_le (ZMod.stdAddChar (a:ZMod q)) (ZMod.stdAddChar (-(a:ZMod q)))
  simp only [ZMod.stdAddChar_apply,Circle.norm_coe] at T
  simp only [ZMod.stdAddChar_apply] at H
  have L := mul_le_mul_of_nonneg_left T (Nat.cast_nonneg (α:=ℝ) q.totient)
  linarith only [H,L]

#print axioms transform
#print axioms odd
#print axioms bound
end
end Arxiv.«2501.03234».ThetaPrimeGaussTest
