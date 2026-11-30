import Green39UniformTestFibres
import Green39TypicalPairMaximum

/-! # A factorial saving for the uniform test-set tail -/

open Real

namespace Green39ContainerTailRates

theorem binomial_damping {C j : ℕ} {q : ℝ} (q0 : 0 ≤ q) (jp : 0<j)
    (scale : 2*((C:ℝ)*q)^2 ≤ j) :
    (C.choose (j+j):ℝ)*q^(j+j) ≤ exp (-(j:ℝ)/2) := by
  have fac : j^j ≤ (j+j).factorial := calc
    _ ≤ (j+1)^j := Nat.pow_le_pow_left (by omega) _
    _ ≤ j.factorial*(j+1)^j := Nat.le_mul_of_pos_left _ j.factorial_pos
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have jj : (0:ℝ)<j := by exact_mod_cast jp
  have rr : ((C:ℝ)*q)^2/j ≤ 1/2 := (div_le_iff₀ jj).mpr (by linarith only [scale])
  have half : (1:ℝ)/2 ≤ exp (-(1/2:ℝ)) := by linarith only [add_one_le_exp (-(1/2:ℝ))]
  calc
    _ ≤ ((C:ℝ)^(j+j)/(j+j).factorial)*q^(j+j) :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div ..) (pow_nonneg q0 _)
    _ ≤ ((C:ℝ)^(j+j)/(j:ℝ)^j)*q^(j+j) := by
      gcongr
      exact_mod_cast fac
    _ = (((C:ℝ)*q)^2/j)^j := by rw [div_pow,←pow_mul,←two_mul,mul_pow];ring
    _ ≤ (exp (-(1/2:ℝ)))^j := pow_le_pow_left₀ (by positivity) (rr.trans half) _
    _ = _ := by rw [←exp_nat_mul];congr 1;ring

theorem total {N D C j : ℕ} {q z : ℝ} (np : 2 ≤ N) (jp : 0<j) (q0 : 0 ≤ q)
    (scale : 2*((C:ℝ)*q)^2 ≤ j) (cost : (2*(D:ℝ)+1)*log N+z ≤ (j:ℝ)/2) :
    ((N*((D+1)*N^D):ℕ):ℝ)*(C.choose (j+j):ℝ)*q^(j+j) ≤ exp (-z) := by
  have small : D+1 ≤ N^D := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=D))).trans (Nat.pow_le_pow_left np _)
  have count : N*((D+1)*N^D) ≤ N^(D+D+1) := by
    rw [pow_succ,pow_add,Nat.mul_comm _ N]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
  have Npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    _ ≤ (N:ℝ)^(D+D+1)*exp (-(j:ℝ)/2) := by
      rw [mul_assoc]
      exact mul_le_mul (by exact_mod_cast count) (binomial_damping q0 jp scale) (by positivity) (by positivity)
    _ = exp (((D+D+1:ℕ):ℝ)*log N-(j:ℝ)/2) := by
      rw [sub_eq_add_neg,exp_add,exp_nat_mul,exp_log Npos,neg_div]
    _ ≤ _ := by apply exp_le_exp.mpr;push_cast;linarith only [cost]

#print axioms binomial_damping
#print axioms total

end Green39ContainerTailRates
