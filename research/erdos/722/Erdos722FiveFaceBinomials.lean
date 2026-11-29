import Erdos722BinomialMatchAvoidance

/-! The reciprocal binomial probabilities for the two free-block sizes at
order 21 plus a nonnegative integer offset. -/
namespace Erdos722.CyclicPacking
noncomputable section

theorem five_free_match_cost (w : ℕ) : binomialMatchCost (w+17) 5 =
    120/(((w:ℝ)+12)*(w+11)*(w+10)*(w+9)*(w+8)) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose (w+12) 5
  norm_num [Nat.descFactorial,Nat.factorial] at eq
  have natEq : (w+12)*(w+11)*(w+10)*(w+9)*(w+8)=120*(w+12).choose 5 := by
    simpa only [show w+12-2=w+10 by omega,show w+12-3=w+9 by omega,show w+12-4=w+8 by omega,
      mul_comm,mul_left_comm,mul_assoc] using eq
  have realEq : ((w:ℝ)+12)*(w+11)*(w+10)*(w+9)*(w+8)=120*((w+12).choose 5:ℝ) := by exact_mod_cast natEq
  rw [binomialMatchCost,show w+17-5=w+12 by omega]
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (show 5≤w+12 by omega)).ne') (by positivity)).mpr
  simpa only [one_mul] using realEq

theorem four_free_match_cost (w : ℕ) : binomialMatchCost (w+17) 4 =
    24/(((w:ℝ)+13)*(w+12)*(w+11)*(w+10)) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose (w+13) 4
  norm_num [Nat.descFactorial,Nat.factorial] at eq
  have natEq : (w+13)*(w+12)*(w+11)*(w+10)=24*(w+13).choose 4 := by
    simpa only [show w+13-2=w+11 by omega,show w+13-3=w+10 by omega,
      mul_comm,mul_left_comm,mul_assoc] using eq
  have realEq : ((w:ℝ)+13)*(w+12)*(w+11)*(w+10)=24*((w+13).choose 4:ℝ) := by exact_mod_cast natEq
  rw [binomialMatchCost,show w+17-4=w+13 by omega]
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (show 4≤w+13 by omega)).ne') (by positivity)).mpr
  simpa only [one_mul] using realEq

#print axioms five_free_match_cost
#print axioms four_free_match_cost
end
end Erdos722.CyclicPacking
