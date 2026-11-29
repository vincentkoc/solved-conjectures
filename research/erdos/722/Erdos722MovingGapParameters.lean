import Erdos722MovingOverlapRate
import Mathlib.Analysis.Real.Sqrt

/-! # An explicit shrinking relative gap for orders q = 4^d -/
namespace Erdos722.BlockRefinements
open Real
noncomputable section

def gapParameter (d : ℕ) : ℝ := 4*sqrt ((d:ℝ)/(4:ℝ)^d)

theorem sixteen_le_power (d : ℕ) (hd : 3≤d) : 16*d≤4^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    omega

theorem gap_nonneg (d : ℕ) : 0≤gapParameter d := by unfold gapParameter;positivity

theorem gap_sq (d : ℕ) : gapParameter d^2=16*(d:ℝ)/(4:ℝ)^d := by
  rw [gapParameter,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem gap_le_one (d : ℕ) (hd : 3≤d) : gapParameter d≤1 := by
  have pow : 0<(4:ℝ)^d := by positivity
  have sz : 16*(d:ℝ)≤(4:ℝ)^d := by exact_mod_cast sixteen_le_power d hd
  have square : gapParameter d^2≤1 := by rw [gap_sq];exact (div_le_one pow).mpr sz
  nlinarith only [square,sq_nonneg (gapParameter d-1)]

/-- A permutation of the V labels costs at most (6d+1)V bits when V=q^3+1. -/
theorem cubic_permutation_cost (d : ℕ) :
    ((4^d)^3+1).factorial≤2^((6*d+1)*((4^d)^3+1)) := by
  let q : ℕ := 4^d
  have qp : 1≤q^3 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide : 1≤4))
  have tower : q^3=2^(6*d) := by
    dsimp [q]
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
    congr 1
    ring
  have size : q^3+1≤2^(6*d+1) := by rw [pow_succ (2:ℕ) (6*d),←tower];omega
  calc (q^3+1).factorial ≤ (q^3+1)^(q^3+1) := Nat.factorial_le_pow _
       _ ≤ (2^(6*d+1))^(q^3+1) := Nat.pow_le_pow_left size _
       _ = _ := (pow_mul ..).symm

#print axioms gap_le_one
#print axioms cubic_permutation_cost
end
end Erdos722.BlockRefinements
