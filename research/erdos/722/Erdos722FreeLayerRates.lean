import Erdos722ScaledBinomialRows

/-! Per-layer costs when each block spends its own free pairs. -/
namespace Erdos722.CyclicPacking
noncomputable section

def tripleRate (n : ℕ) : ℝ := 1/18*((n:ℝ)^3/(n.choose 3:ℝ))
def quadrupleRate (n : ℕ) : ℝ :=
  1/96*((n:ℝ)^4/((n-4).choose 4:ℝ))+1/48*((n:ℝ)^3/(n.choose 4:ℝ))
def quintupleRate (n : ℕ) : ℝ :=
  1/800*((n:ℝ)^5/((n-5).choose 5:ℝ))+1/100*((n:ℝ)^3/(n.choose 5:ℝ))

theorem free_layer_rates_at_twenty_three {n : ℕ} (large : 23≤n) :
    tripleRate n≤19/20 ∧ quadrupleRate n≤19/20 ∧ quintupleRate n≤19/20 := by
  have compare {a i j : ℕ} (fit : a+j≤23) (deg : i≤j) :=
    binomial_ratio_antitone (by decide : 0<23) large fit deg
  have t := compare (a:=0) (i:=3) (j:=3) (by decide) (by decide)
  have f := compare (a:=4) (i:=4) (j:=4) (by decide) (by decide)
  have g := compare (a:=0) (i:=3) (j:=4) (by decide) (by decide)
  have u := compare (a:=5) (i:=5) (j:=5) (by decide) (by decide)
  have w := compare (a:=0) (i:=3) (j:=5) (by decide) (by decide)
  simp only [Nat.sub_zero] at t g w
  have a : tripleRate n≤tripleRate 23 :=
    mul_le_mul_of_nonneg_left t (by positivity)
  have b : quadrupleRate n≤quadrupleRate 23 :=
    add_le_add (mul_le_mul_of_nonneg_left f (by positivity)) (mul_le_mul_of_nonneg_left g (by positivity))
  have c : quintupleRate n≤quintupleRate 23 :=
    add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) (mul_le_mul_of_nonneg_left w (by positivity))
  refine ⟨a.trans ?_,b.trans ?_,c.trans ?_⟩ <;>
    norm_num [tripleRate,quadrupleRate,quintupleRate,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

#print axioms free_layer_rates_at_twenty_three
end
end Erdos722.CyclicPacking
