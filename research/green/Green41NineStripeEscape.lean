import Green41PyjamaAxisSlopes
import Green41IrrationalHorizontalPhase

/-! # Horizontal points outside all nine rotations below half-width two sevenths -/

namespace Green41NineStripeEscape

open Green41NinePyjamaDirections Green41RotatedStripeProjection Green41PyjamaPhaseRows

theorem gap {ε x : ℝ} (k : ℤ) (lo : ε < x-(k:ℝ)) (hi : x-(k:ℝ)<1-ε) : ¬Near ε x := by
  rintro ⟨j,hj⟩
  obtain ⟨l,u⟩ := abs_le.mp hj
  by_cases h : j ≤ k
  · have : (j:ℝ) ≤ k := by exact_mod_cast h
    linarith
  · have le : k+1 ≤ j := by omega
    have : (k:ℝ)+1 ≤ j := by exact_mod_cast le
    linarith

theorem escape {ε : ℝ} (hε : ε<2/7) :
    ∃ x : ℝ, ∀ i j : Fin 3, ¬Near ε (proj (normal i j) (x:ℂ)) := by
  obtain ⟨n,m,h⟩ := Green41IrrationalHorizontalPhase.approximate (δ := 2/7-ε) (by linarith)
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  refine ⟨9/7+6*(n:ℝ),?_⟩
  intro i j
  rw [real_axis]
  rcases Green41PyjamaAxisSlopes.slopes i j with s|s|s|s|s <;> rw [s]
  · apply gap (1+6*n) <;> push_cast <;> linarith
  · apply gap (-1-3*n) <;> push_cast <;> linarith
  · apply gap (2*n) <;> push_cast <;> linarith
  · apply gap (m-n) <;> push_cast <;> nlinarith only [hl,hu,hε]
  · apply gap (-1-n-m) <;> push_cast <;> nlinarith only [hl,hu,hε]

end Green41NineStripeEscape

#print axioms Green41NineStripeEscape.escape
