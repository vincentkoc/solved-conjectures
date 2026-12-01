import Erdos478BinomialSmoothingOperator

/-! Alternating a stopped geometric score against a binomial sample leaves
one signed Pascal coefficient. The stop may exceed the population size. -/
namespace Erdos478.BinomialReadout

noncomputable def stopped (a s : ℝ) (j h : ℕ) : ℝ := if h≤j then (-a/s)^h else 0

theorem stopped_zero_next (a s : ℝ) (h : ℕ) : stopped a s 0 (h+1)=0 := by simp [stopped]

theorem stopped_succ (a s : ℝ) (j h : ℕ) : stopped a s (j+1) (h+1)=(-a/s)*stopped a s j h := by
  by_cases hj : h≤j <;> simp [stopped,hj,pow_succ']

theorem stopped_transform {s : ℝ} (sp : s≠0) (n j : ℕ) :
    trials s (n+1) (stopped (1-s) s j)=(1-s)^(n+1)*((-1:ℝ)^j*((n.choose j):ℝ)) := by
  let a := 1-s
  change trials s (n+1) (stopped a s j)=a^(n+1)*((-1:ℝ)^j*((n.choose j):ℝ))
  have cancel : s*(-a/s)= -a := by field_simp
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [trials,stopped,a]
    | succ j =>
      simp only [trials,stopped,Nat.zero_le,if_true,pow_zero,Nat.succ_le_succ_iff,Nat.zero_add,
        pow_one,Nat.choose_zero_succ,Nat.cast_zero,mul_zero]
      change (1-s)*1+s*(-a/s)=0
      rw [cancel]
      simp [a]
  | succ n ih =>
    cases j with
    | zero =>
      rw [trials,ih]
      simp only [stopped_zero_next,trials_const,mul_zero,add_zero,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
      change a*a^(n+1)=a^(n+1+1)
      exact (pow_succ' ..).symm
    | succ j =>
      rw [trials,ih,show (fun h ↦ stopped a s (j+1) (h+1))=(fun h ↦ (-a/s)*stopped a s j h) from funext (stopped_succ a s j),
        trials_mul,ih,←mul_assoc s,cancel]
      simp only [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      change a*_ + -a*_=_
      ring

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.stopped
#print axioms Erdos478.BinomialReadout.stopped_zero_next
#print axioms Erdos478.BinomialReadout.stopped_succ
#print axioms Erdos478.BinomialReadout.stopped_transform
