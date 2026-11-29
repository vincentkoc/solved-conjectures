import Erdos722ScaledBinomialRows

/-! A uniform finite budget for distinct-block matches and all periodic
free subsets. Its maximum over free orders at least sixty occurs at sixty. -/
namespace Erdos722.CyclicPacking
noncomputable section

def fiveFreeBudget (n : ℕ) : ℝ :=
  1/800*((n:ℝ)^5/((n-5).choose 5:ℝ)) + 1/96*((n:ℝ)^4/((n-4).choose 4:ℝ)) +
  1/18*((n:ℝ)^3/(n.choose 3:ℝ)) + 1/100*((n:ℝ)^3/(n.choose 5:ℝ))

theorem five_free_budget_at_sixty : fiveFreeBudget 60 = 4180324110/4188557087 := by
  norm_num [fiveFreeBudget,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

theorem five_free_budget_lt_one {n : ℕ} (large : 60≤n) : fiveFreeBudget n<1 := by
  have compare {a i j : ℕ} (fit : a+j≤60) (deg : i≤j) :=
    binomial_ratio_antitone (by decide : 0<60) large fit deg
  have sub : fiveFreeBudget n≤fiveFreeBudget 60 := by
    unfold fiveFreeBudget
    have a := compare (a:=5) (i:=5) (j:=5) (by decide) (by decide)
    have b := compare (a:=4) (i:=4) (j:=4) (by decide) (by decide)
    have c := compare (a:=0) (i:=3) (j:=3) (by decide) (by decide)
    have d := compare (a:=0) (i:=3) (j:=5) (by decide) (by decide)
    simp only [Nat.sub_zero] at c d
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
      (mul_le_mul_of_nonneg_left b (by positivity))) (mul_le_mul_of_nonneg_left c (by positivity)))
      (mul_le_mul_of_nonneg_left d (by positivity))
  apply sub.trans_lt
  rw [five_free_budget_at_sixty]
  norm_num

#print axioms five_free_budget_at_sixty
#print axioms five_free_budget_lt_one
end
end Erdos722.CyclicPacking
