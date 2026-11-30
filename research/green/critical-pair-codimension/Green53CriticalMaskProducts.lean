import Green53HistogramDecay

/-! # An elementary critical-rate inequality for all proper quotient overlaps -/

open scoped Pointwise

open Finset
namespace Green53CriticalPairCodimension
open scoped Classical

theorem quadratic_binomial {x : ℝ} (pos : 0≤x) (le : x≤1) (k : ℕ) :
    (1+x)^k≤1+(k:ℝ)*x+(2^k-(k:ℝ)-1)*x^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have coef : 0≤(2:ℝ)^k-(k:ℝ)-1 := by
      have h : (k:ℝ)+1≤2^k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=k))
      linarith
    have tail := mul_nonneg (mul_nonneg coef (sq_nonneg x)) (sub_nonneg.mpr le)
    have step := mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+x)
    rw [pow_succ,pow_succ (2:ℝ),Nat.cast_succ]
    nlinarith only [step,tail]

theorem upper_proper_rate {k : ℕ} (three : 3≤k) {h : ℝ} (one : 1≤h) (small : 2*h≤2^k) :
    h*(1+1/h)^k≤2^k := by
  have sizes (j : ℕ) (hj : 3≤j) : 2*(j+1)≤2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have budget : (2:ℝ)*((k:ℝ)+1)≤2^k := by exact_mod_cast sizes k three
  have hp : 0<h := by linarith
  have q := quadratic_binomial (one_div_pos.mpr hp).le ((div_le_one hp).mpr one) k
  have both := mul_le_mul_of_nonneg_left q (sq_nonneg h)
  have comp := mul_nonneg (sub_nonneg.mpr one) (by linarith : 0≤(2:ℝ)^k-(k:ℝ)-1-h)
  apply le_of_mul_le_mul_left (a:=h) _ hp
  have eqn : h^2*(1+(k:ℝ)*(1/h)+(2^k-(k:ℝ)-1)*(1/h)^2)=h^2+(k:ℝ)*h+(2^k-(k:ℝ)-1) := by field_simp <;> ring
  rw [eqn] at both
  nlinarith only [both,comp]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.quadratic_binomial
#print axioms Green53CriticalPairCodimension.upper_proper_rate
