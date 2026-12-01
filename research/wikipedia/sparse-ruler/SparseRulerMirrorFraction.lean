import SparseRulerReflectionBudget

/-! Quantitative loss of reflection symmetry at the Wichmann length scale. -/
namespace SparseRuler.ReflectionBounds

theorem quadratic_budget {g : List ℕ} (h : IsComplete g) (c : ℕ) :
    4*g.sum+2+(core (marks g) c).card^2 ≤
      2*(marks g).card^2 + (core (marks g) c).card := by
  have hb := reflection_budget h c
  rw [Nat.choose_two_right, Nat.add_sub_cancel] at hb
  have hdiv := Nat.div_mul_le_self (((core (marks g) c).card+1)*(core (marks g) c).card) 2
  nlinarith

theorem reflected_fraction {g : List ℕ} (h : IsComplete g)
    (length_scale : (marks g).card^2 ≤ 3*g.sum) (c : ℕ) :
    3*(core (marks g) c).card^2+6 ≤
      2*(marks g).card^2+3*(core (marks g) c).card := by
  have hb := quadratic_budget h c
  omega

theorem wichmann_length_scale (r e : ℕ) (hr : 2 ≤ r) (he : e < 6) :
    ((wichmannGaps r (2*r+e)).length+1)^2 ≤ 3*(wichmannGaps r (2*r+e)).sum := by
  rw [wichmannGaps_length, wichmannGaps_sum]
  interval_cases e <;> nlinarith

#print axioms SparseRuler.ReflectionBounds.quadratic_budget
#print axioms SparseRuler.ReflectionBounds.reflected_fraction
#print axioms SparseRuler.ReflectionBounds.wichmann_length_scale
end SparseRuler.ReflectionBounds
