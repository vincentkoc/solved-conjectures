import Mathlib

/-! # An explicit binomial gap for balls wider than half the cube -/

open scoped Pointwise

namespace Green53BasisHoles

theorem choose_product_bound (A B U V t : ℕ) (step : ∀ j < t, U*(A-j) ≤ V*(B-j)) :
    U^t * A.choose t ≤ V^t * B.choose t := by
  have aux (k : ℕ) (hk : k ≤ t) : U^k * A.descFactorial k ≤ V^k * B.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Nat.mul_le_mul (step k (by omega)) (ih (by omega))
      simpa only [pow_succ,Nat.descFactorial_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have h := aux t le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  apply Nat.le_of_mul_le_mul_left (c:=t.factorial)
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  · exact Nat.factorial_pos _

theorem ball_sampling_gain (n R t Q : ℕ) (pin : 8*t ≤ n) (rad : 2*R ≤ n+2*t) (span : n ≤ Q*t) :
    (Q+1)^t * (n-8*t).choose t ≤ (2*Q)^t * (n-R).choose t := by
  apply choose_product_bound
  intro j hj
  have lower : n-8*t-j+t ≤ 2*(n-R-j) := by omega
  have h := Nat.mul_le_mul_left Q lower
  have len : n-8*t-j ≤ Q*t := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans span)
  nlinarith

theorem block_gain (Q : ℕ) (hq : 0<Q) : 2*Q^Q ≤ (Q+1)^Q := by
  have aux (k : ℕ) : (k+Q)*Q^k ≤ Q*(Q+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have grow := Nat.mul_le_mul_right (Q+1) ih
      rw [pow_succ,pow_succ]
      nlinarith [Nat.zero_le (k*Q^k)]
  have h := aux Q
  apply Nat.le_of_mul_le_mul_left (c:=Q) _ hq
  nlinarith

theorem explicit_binomial_gap (n R Q m b K : ℕ) (hq : 0<Q)
    (pin : 8*(Q*m) ≤ n) (rad : 2*R ≤ n+2*(Q*m)) (span : n ≤ Q*(Q*m))
    (budget : b+K+1 ≤ m) :
    K*2^b*(n-8*(Q*m)).choose (Q*m) < 2^(Q*m)*(n-R).choose (Q*m) := by
  let t := Q*m
  have h := ball_sampling_gain n R t Q pin rad span
  have factor : 2^m * Q^t ≤ (Q+1)^t := by
    have f := Nat.pow_le_pow_left (block_gain Q hq) m
    simpa only [t,mul_pow,pow_mul] using f
  have size : K*2^b < 2^m := by
    calc
      _ < 2^(K+1)*2^b := Nat.mul_lt_mul_of_pos_right (by have := Nat.lt_two_pow_self (n:=K+1); omega) (by positivity)
      _ = 2^(K+1+b) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have positive : 0 < (n-R).choose t := Nat.choose_pos (by dsimp [t] at *; omega)
  by_cases empty : (n-8*t).choose t = 0
  · change K*2^b*(n-8*t).choose t < _
    rw [empty,mul_zero]
    exact Nat.mul_pos (by positivity) positive
  · have strict := Nat.mul_lt_mul_of_pos_right size (Nat.pos_of_ne_zero empty)
    have lower := Nat.mul_le_mul_right ((n-8*t).choose t) factor
    apply Nat.lt_of_mul_lt_mul_left (a:=Q^t)
    calc
      _ < Q^t*(2^m*(n-8*t).choose t) := Nat.mul_lt_mul_of_pos_left strict (by positivity)
      _ ≤ (Q+1)^t*(n-8*t).choose t := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lower
      _ ≤ _ := by simpa only [t,mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

end Green53BasisHoles

#print axioms Green53BasisHoles.choose_product_bound
#print axioms Green53BasisHoles.ball_sampling_gain
#print axioms Green53BasisHoles.block_gain
#print axioms Green53BasisHoles.explicit_binomial_gap
