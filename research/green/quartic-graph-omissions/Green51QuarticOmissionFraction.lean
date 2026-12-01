import Green51QuarticPolynomialBudget

/-! # A relative error for the omitted fraction -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

theorem relative_error {m k M : ℕ} (hm : 0 < m)
    (bound : (2^m-1)*2^m ≤ 2^k*(M+k*(2^m-1)+2^m*2^((3*m+3)/4+1))) :
    (1:ℝ)/2^k-(k:ℝ)/2^m-4/2^(m/4) ≤ (M:ℝ)/((2^m-1)*2^m) := by
  let q : ℝ := 2^m
  let R : ℝ := 2^k
  let S : ℝ := 2^(m/4)
  let B : ℝ := 2^((3*m+3)/4+1)
  have n : 1 ≤ (2:ℕ)^m := Nat.one_le_two_pow
  have q2 : 2 ≤ q := le_of_eq_of_le (by norm_num : (2:ℝ)=(2:ℝ)^1)
    (pow_le_pow_right₀ (by norm_num) hm)
  have hR : 0 < R := by dsimp [R];positivity
  have hS : 0 < S := by dsimp [S];positivity
  have hq : 0 < q := by linarith
  have hqm : 0 < q-1 := by linarith
  have prod : B*S=2*q := by
    dsimp [B,S,q]
    rw [←pow_add,show (3*m+3)/4+1+m/4=m+1 by omega,pow_succ,mul_comm]
  have raw : (q-1)*q ≤ R*((M:ℝ)+(k:ℝ)*(q-1)+q*B) := by
    have z : ((((2^m-1)*2^m:ℕ):ℝ)) ≤ ((2^k*(M+k*(2^m-1)+2^m*2^((3*m+3)/4+1)):ℕ):ℝ) := by exact_mod_cast bound
    push_cast [Nat.cast_sub n] at z
    exact z
  have e : (1:ℝ)/R-(k:ℝ)/q-B/(q-1) ≤ (M:ℝ)/((q-1)*q) := by
    field_simp [hR.ne',hq.ne',hqm.ne']
    nlinarith only [raw]
  have tail : B/(q-1) ≤ 4/S := (div_le_div_iff₀ hqm hS).mpr (by linarith only [prod,q2])
  change (1:ℝ)/R-(k:ℝ)/q-4/S ≤ (M:ℝ)/((q-1)*q)
  linarith only [e,tail]

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.relative_error
