import Mathlib.Tactic

/-! Numerical first-moment bounds for regular translates of pair designs. -/
namespace Erdos722.RegularPacking

theorem six_regular_cost {x : ℝ} (large : 31 ≤ x) :
    720 / (1800 * (3/5 : ℝ)^6 * x) +
      x*(x-1)^2 / (2*(x-2)*(x-4)*(x-6)) < 1 := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x=y+31 := ⟨x-31, by linarith, by ring⟩
  have off : 720 / (1800 * (3/5 : ℝ)^6 * (y+31)) < 2/7 := by
    apply (div_lt_iff₀ (by positivity)).2
    apply sub_pos.mp
    ring_nf
    positivity
  have self : (y+31)*(y+31-1)^2 / (2*(y+31-2)*(y+31-4)*(y+31-6)) < 5/7 := by
    apply (div_lt_iff₀ (by ring_nf; positivity)).2
    apply sub_pos.mp
    ring_nf
    positivity
  linarith

theorem five_regular_cost {x : ℝ} (large : 25 ≤ x) :
    ((3/20 : ℝ)*x^2*(x-1)^3) / ((x-5)*(x-6)*(x-7)*(x-8)*(x-9)) +
      ((6/5 : ℝ)*x*(x-1)) / ((x-2)*(x-3)*(x-4)) < 1 := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x=y+25 := ⟨x-25, by linarith, by ring⟩
  have off : ((3/20 : ℝ)*(y+25)^2*(y+25-1)^3) /
      ((y+25-5)*(y+25-6)*(y+25-7)*(y+25-8)*(y+25-9)) < 7/10 := by
    apply (div_lt_iff₀ (by ring_nf; positivity)).2
    apply sub_pos.mp
    ring_nf
    positivity
  have self : ((6/5 : ℝ)*(y+25)*(y+25-1)) /
      ((y+25-2)*(y+25-3)*(y+25-4)) < 1/10 := by
    apply (div_lt_iff₀ (by ring_nf; positivity)).2
    apply sub_pos.mp
    ring_nf
    positivity
  linarith

#print axioms six_regular_cost
#print axioms five_regular_cost
end Erdos722.RegularPacking
