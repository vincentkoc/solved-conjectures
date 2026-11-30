import Green88QuadricProjectionWitness
import Green88CoordinateColourPacking
import Green88RealQuadraticFields

/-! Six projection colours suffice even with a trilinear monomial.
At a singular root the first derivative supplies a lower-degree surface. -/

namespace Green88TrilinearSurfacePacking

open Green88QuadraticGradientColours Green88ComparableSliceSecants Green88QuadricProjectionWitness
open Green88RealQuadraticFields Arxiv.«1609.08688»

theorem slice_secants (Q : Quad) (c : ℝ) : sliceSecants (twisted Q c) (twistDeriv Q c) := by
  intro x y a ha
  fin_cases a <;>
    first | change x 0 = y 0 at ha | change x 1 = y 1 at ha | change x 2 = y 2 at ha
  all_goals
    simp [secant, Fin.sum_univ_three, twistDeriv, twisted, Green88RealQuadraticFields.deriv,
      eval, Matrix.vecHead, Matrix.vecTail]
    rw [ha]
    ring

theorem surface_colours (Q : Quad) (c : ℝ) {z : Point} (hz : twisted Q c z ≠ 0) :
    ∃ col, separatesRoots (twisted Q c) col := by
  by_cases hc : c = 0
  · subst c
    have eq : twisted Q 0 = eval Q := by funext x; simp [twisted]
    rw [eq] at hz ⊢
    exact quadric_colours (quadratic_secants Q) (z := z) hz
  · obtain ⟨w, hw⟩ := firstPartial_nontrivial Q hc
    obtain ⟨base, hb⟩ := quadric_colours (quadratic_secants (firstPartial Q c)) hw
    apply extend_colours (slice_secants Q c) (base := base)
    intro x y _ _ dx dy hxy hcol
    apply hb x y _ _ hxy hcol <;> rw [firstPartial_eval]
    · exact congrFun dx 0
    · exact congrFun dy 0

theorem box_bound {S : Finset Point} (B : Fin 3 → Finset ℝ)
    (hB : ∀ x ∈ S, ∀ i, x i ∈ B i) (hp : (S : Set Point).Pairwise IsComparable₂)
    (Q : Quad) (c : ℝ) (hn : ∃ z, twisted Q c z ≠ 0) (hs : ∀ x ∈ S, twisted Q c x = 0) :
    S.card ≤ 2 * ∑ i, (B i).card := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨col, hc⟩ := surface_colours Q c hz
  apply Green88CoordinateColourPacking.card_le B hB col
  intro x hx y hy hcol he
  by_contra hne
  exact hc x y (hs x hx) (hs y hy) (hp hx hy hne) hcol he

end Green88TrilinearSurfacePacking

#print axioms Green88TrilinearSurfacePacking.slice_secants
#print axioms Green88TrilinearSurfacePacking.surface_colours
#print axioms Green88TrilinearSurfacePacking.box_bound
