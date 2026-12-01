import PittelTwoFirmLaw
import PittelFullSupport
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Compare the finite formulas against the original uniform measure and its two moments. -/

set_option pp.fullNames true
open Finset MeasureTheory StableMarriage.Unbalanced
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

theorem uniform_integral (n m : ℕ) (f : Profile n m → ℝ) :
    (∫ p, f p ∂(uniformProfile n m).toMeasure)=avg f := by
  let _ : MeasurableSingletonClass (Profile n m) := ⟨fun _ => MeasurableSet.of_discrete⟩
  rw [PMF.integral_eq_sum]
  simp only [uniformProfile,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,avg,div_eq_mul_inv,←sum_mul,mul_comm]

theorem original {n m : ℕ} (h : n ≤ m) (f : ℕ → ℝ) :
    (∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure) =
      (∑ k ∈ range (n^2+1), (m.choose k:ℝ)*coefficient n k f)/(m.descFactorial n:ℝ)^n := by
  rw [uniform_integral,histogram h]

theorem original_two {m : ℕ} (h : 2 ≤ m) (f : ℕ → ℝ) :
    (∫ p : Profile 2 m, f (numStableMatchings p) ∂(uniformProfile 2 m).toMeasure) =
      f 1+(f 2-f 1)/(4*(m:ℝ)*(m-1:ℝ)) := by
  rw [uniform_integral,two_firms h]
  have h₁ : 1 ≤ m := le_trans (by decide : 1 ≤ 2) h
  simp only [show m.descFactorial 2=(m-1)*m by simp [Nat.descFactorial_succ],
    Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_one]
  ring

theorem original_moments {m : ℕ} (h : 2 ≤ m) :
    expectedNumStableMatchings 2 m = 1+1/(4*(m:ℝ)*(m-1)) ∧
    secondMomentNumStableMatchings 2 m = 1+3/(4*(m:ℝ)*(m-1)) := by
  constructor
  · have H := original_two h (fun x => (x:ℝ))
    norm_num only [Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num] at H
    exact H
  · convert original_two h (fun x => (x:ℝ)^2) using 1 <;> norm_num [secondMomentNumStableMatchings]

#print axioms Arxiv.«1701.08900».RankPatterns.original
#print axioms Arxiv.«1701.08900».RankPatterns.original_two
#print axioms Arxiv.«1701.08900».RankPatterns.original_moments

end Arxiv.«1701.08900».RankPatterns
