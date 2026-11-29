import ThetaOddHyperbolaSieve
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! The odd Möbius density is the reciprocal of the odd square-sum. -/
noncomputable section
open Real Complex DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.Moebius
namespace Arxiv.«2501.03234».ThetaOddMobiusDensity
open ThetaOddHyperbolaSieve

lemma principal (n : ℕ) : (1:DirichletCharacter ℂ 2) n=if n%2=1 then 1 else 0 := by
  by_cases h : n%2=1
  · rw [if_pos h,MulChar.one_apply ((ZMod.isUnit_iff_coprime n 2).mpr ((Nat.odd_iff.mpr h).coprime_two_right))]
  · rw [if_neg h,(1:DirichletCharacter ℂ 2).map_nonunit (fun z => h
      (Nat.odd_iff.mp ((ZMod.isUnit_iff_coprime n 2).mp z).odd_of_right))]

theorem original : (∑' k : ℕ,coeff k/(k:ℝ)^2)=8/π^2 := by
  let χ : DirichletCharacter ℂ 2 := 1
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ (s:=(2:ℂ)) (by norm_num)
  have ht : _root_.LSeries ↗χ 2=(Real.pi:ℂ)^2/8 := by
    rw [← LFunction_eq_LSeries χ (by norm_num)]
    change LFunctionTrivChar 2 2=_
    rw [LFunctionTrivChar_eq_mul_riemannZeta (by norm_num),riemannZeta_two]
    norm_num [Complex.cpow_neg]
    ring
  have eq : _root_.LSeries (↗χ * ↗μ) 2=↑(∑' k : ℕ,coeff k/(k:ℝ)^2) := by
    rw [LSeries,Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases z : n=0
    · subst n;simp [LSeries.term,coeff]
    rw [LSeries.term_def,if_neg z]
    change (χ n*((ArithmeticFunction.moebius n:ℤ):ℂ))/(n:ℂ)^(2:ℂ)=_
    rw [show (2:ℂ)=(2:ℕ) by norm_num,Complex.cpow_natCast,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
    dsimp only [χ]
    rw [principal]
    by_cases ho : n%2=1 <;> simp [ho,coeff]
  rw [ht,eq] at h
  have co : (↑(π^2/8:ℝ):ℂ)=(π:ℂ)^2/8 := by push_cast;rfl
  rw [←co,←Complex.ofReal_mul,←Complex.ofReal_one,Complex.ofReal_inj] at h
  apply (eq_div_iff (pow_ne_zero 2 Real.pi_ne_zero)).mpr
  linarith only [h]

#print axioms original
end Arxiv.«2501.03234».ThetaOddMobiusDensity
