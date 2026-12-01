import FormalConjectures.Wikipedia.RationalDistanceProblem

/-! Integer hypotenuse gaps for two adjacent vertices of a unit square. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

/-- Integer coordinates after clearing a common positive denominator. -/
structure Bottom (q x y a b : ℤ) : Prop where
  left : 0 ≤ x
  right : x ≤ q
  above : 0 < y
  length₀ : 0 ≤ a
  length₁ : 0 ≤ b
  square₀ : a^2 = x^2 + y^2
  square₁ : b^2 = (q-x)^2 + y^2

private theorem leg_lt {u y r : ℤ} (hu : 0 ≤ u) (hy : 0 < y)
    (hr : 0 ≤ r) (h : r^2 = u^2 + y^2) : u < r := by
  by_contra! hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hu hr), sq_pos_of_pos hy]

/-- The ordered gaps are positive integers and determine both horizontal legs. -/
theorem gaps {q x y a b : ℤ} (h : Bottom q x y a b) :
    0 < a-x ∧ 0 < b-(q-x) ∧
    (a-x)*(2*x+(a-x)) = y^2 ∧
    (b-(q-x))*(2*(q-x)+(b-(q-x))) = y^2 := by
  refine ⟨sub_pos.mpr (leg_lt h.left h.above h.length₀ h.square₀),
    sub_pos.mpr (leg_lt (by linarith [h.right]) h.above h.length₁ h.square₁), ?_, ?_⟩
  · nlinarith [h.square₀]
  · nlinarith [h.square₁]

/-- For fixed gaps the squared height is affine in the denominator. -/
theorem height_identity {q x y a b : ℤ} (h : Bottom q x y a b) :
    let k := a-x
    let l := b-(q-x)
    (k+l)*y^2 = 2*k*l*q+k*l*(k+l) := by
  dsimp only
  obtain ⟨_, _, h₀, h₁⟩ := gaps h
  linear_combination -(b-(q-x))*h₀ - (a-x)*h₁

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.gaps
#print axioms RationalDistanceProblem.Edge.height_identity
