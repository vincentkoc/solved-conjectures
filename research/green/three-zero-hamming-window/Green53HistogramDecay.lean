import Green53ParityHistogramTests
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential decay when three or more bases are present -/

open scoped Pointwise

open Finset
namespace Green53ThreeZeroHammingWindow
open scoped Classical

theorem alphabet_decay {k : ℕ} (three : 2≤k) : (1+1/(2:ℝ)^k)^(k+1)<2 := by
  by_cases small : k=2
  · rw [small]; norm_num
  have budget (j : ℕ) (lo : 3≤j) : 2*(j+1)≤2^j := by
    induction j,lo using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have half : ((k:ℝ)+1)*(1/2^k)≤1/2 := by
    have h : (2:ℝ)*(k+1)≤2^k := by exact_mod_cast budget k (by omega)
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have bound := pow_le_pow_left₀ (by positivity : 0≤1+1/(2:ℝ)^k)
    (by linarith [Real.add_one_le_exp (1/(2:ℝ)^k)] : 1+1/(2:ℝ)^k≤Real.exp (1/2^k)) (k+1)
  have exp_eq := Real.exp_nat_mul (1/(2:ℝ)^k) (k+1)
  rw [←exp_eq] at bound
  have strict : Real.exp (1/2:ℝ)<2 := by
    have less := Real.exp_one_lt_d9
    have id : Real.exp (1/2:ℝ)*Real.exp (1/2:ℝ)=Real.exp 1 := by rw [←Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1/2:ℝ)]
  exact bound.trans_lt ((Real.exp_le_exp.mpr (by simpa using half)).trans_lt strict)

theorem histogram_decay {k : ℕ} (three : 2≤k) (n : ℕ) :
    (1+1/(2:ℝ)^k)^n/2^(n/(k+1)) ≤
      2^(k+1)*((1+1/(2:ℝ)^k)^(k+1)/2)^(n/(k+1)) := by
  let A : ℝ := 1+1/2^k
  have pos : 0≤A := by dsimp [A]; positivity
  have le : A≤2 := by
    have h : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
    dsimp [A]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h]
  have rem : A^(n%(k+1))≤2^(k+1) := (pow_le_pow_left₀ pos le _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ (Nat.succ_pos _)).le)
  have id : A^n=A^(n%(k+1))*(A^(k+1))^(n/(k+1)) := by
    rw [←pow_mul,←pow_add,Nat.mod_add_div]
  change A^n/_≤_*(_/_)^_
  rw [id,div_pow]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rem (by positivity)) (by positivity)).trans_eq (by ring)

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.alphabet_decay
#print axioms Green53ThreeZeroHammingWindow.histogram_decay
