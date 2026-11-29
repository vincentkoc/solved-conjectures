import Green53HammingBinomialGap

/-! # The exact logarithmic budget in the sampled binomial inequality -/

open scoped Pointwise

namespace Green53GrowingBasisCovers
open Green53BasisHoles

theorem log_budget_gap (n R Q m b K : ℕ) (hq : 0<Q)
    (pin : 8*(Q*m)≤n) (rad : 2*R≤n+2*(Q*m)) (span : n≤Q*(Q*m))
    (budget : K*2^b<2^m) :
    K*2^b*(n-8*(Q*m)).choose (Q*m) < 2^(Q*m)*(n-R).choose (Q*m) := by
  let t := Q*m
  have gain := ball_sampling_gain n R t Q pin rad span
  have block : 2^m*Q^t≤(Q+1)^t := by
    simpa only [t,mul_pow,pow_mul] using Nat.pow_le_pow_left (block_gain Q hq) m
  have pos : 0<(n-R).choose t := Nat.choose_pos (by dsimp [t] at *; omega)
  by_cases empty : (n-8*t).choose t=0
  · change K*2^b*(n-8*t).choose t < _
    rw [empty,mul_zero]
    exact Nat.mul_pos (by positivity) pos
  · apply Nat.lt_of_mul_lt_mul_left (a:=Q^t)
    calc
      _ < Q^t*(2^m*(n-8*t).choose t) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right budget (Nat.pos_of_ne_zero empty)) (by positivity)
      _ ≤ (Q+1)^t*(n-8*t).choose t := by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right ((n-8*t).choose t) block
      _ ≤ _ := by simpa only [t,mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using gain
end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.log_budget_gap
