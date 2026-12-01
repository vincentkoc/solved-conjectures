import RationalDistanceEdgeDiscriminant

/-! Bounded gap pairs near the interior of a horizontal edge. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

/-- Horizontal position in a compact subinterval of the edge; squared height at most Tq. -/
structure Window (M T q x y : ℤ) : Prop where
  denominator : 0<q
  multiplier : 0≤M
  west : q≤M*x
  east : q≤M*(q-x)
  height : y^2≤T*q

private theorem gap_bound {M T q x y k : ℤ} (hq : 0<q) (hM : 0≤M) (_hx : 0≤x)
    (hk : 0<k) (hw : q≤M*x) (hy : y^2≤T*q) (he : k*(2*x+k)=y^2) : k≤M*T := by
  apply le_of_mul_le_mul_right (a:=q) _ hq
  calc
    k*q ≤ k*(M*x) := mul_le_mul_of_nonneg_left hw hk.le
    _ = M*(k*x) := by ring
    _ ≤ M*y^2 := by
      apply mul_le_mul_of_nonneg_left _ hM
      rw [← he]
      exact mul_le_mul_of_nonneg_left (by omega) hk.le
    _ ≤ M*(T*q) := mul_le_mul_of_nonneg_left hy hM
    _ = M*T*q := by ring

theorem window_gaps {M T q x y a b : ℤ} (h : Bottom q x y a b) (w : Window M T q x y) :
    a-x ∈ Set.Icc 1 (M*T) ∧ b-(q-x) ∈ Set.Icc 1 (M*T) := by
  obtain ⟨hk,hl,h₀,h₁⟩ := gaps h
  exact ⟨⟨by omega,gap_bound w.denominator w.multiplier h.left hk w.west w.height h₀⟩,
    ⟨by omega,gap_bound w.denominator w.multiplier (by linarith [h.right]) hl w.east w.height h₁⟩⟩

/-- The deviation in the horizontal numerator from its rational limiting slope is constant. -/
theorem horizontal_identity {q x y a b : ℤ} (h : Bottom q x y a b) :
    let k := a-x
    let l := b-(q-x)
    2*(k+l)*x = 2*l*q+(l-k)*(k+l) := by
  dsimp only
  obtain ⟨_,_,h₀,h₁⟩ := gaps h
  linear_combination h₀-h₁

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.window_gaps
#print axioms RationalDistanceProblem.Edge.horizontal_identity
