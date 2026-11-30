import Green88PolarSecantSeparation

/-! A projection colour function separates all comparable roots of a quadric. -/

namespace Green88QuadricProjectionWitness

open Green88QuadraticGradientColours Green88ComparableSliceSecants Green88PolarSecantSeparation
open Arxiv.«1609.08688»

noncomputable def pick (g : Point) : Colour :=
  if h : g ≠ 0 then Classical.choose (exists_colour h) else (0, false)

theorem pick_fits {g : Point} (h : g ≠ 0) : fits (pick g) g := by
  simp only [pick, dif_pos h]
  exact Classical.choose_spec (exists_colour h)

def separatesRoots (F : Point → ℝ) (col : Point → Colour) : Prop :=
  ∀ x y, F x = 0 → F y = 0 → IsComparable₂ x y → col x = col y →
    x (col x).1 ≠ y (col x).1

theorem quadric_colours {F : Point → ℝ} {d : Point → Point}
    (hs : quadraticSecants F d) {z : Point} (hz : F z ≠ 0) :
    ∃ col, separatesRoots F col := by
  refine ⟨fun x => pick (normal d z x), ?_⟩
  intro x y hx hy hxy hc he
  have fx := pick_fits (normal_ne hs hz hx)
  have fy := pick_fits (normal_ne hs hz hy)
  change pick (normal d z x) = pick (normal d z y) at hc
  rw [← hc] at fy
  exact separates hs hx hy fx fy he hxy

def sliceSecants (F : Point → ℝ) (d : Point → Point) : Prop :=
  ∀ (x y : Point) (a : Fin 3), x a = y a →
    secant (d x + d y) x y = 2 * (F y - F x)

theorem extend_colours {F : Point → ℝ} {d : Point → Point} (hs : sliceSecants F d)
    {base : Point → Colour}
    (hbase : ∀ x y, F x = 0 → F y = 0 → d x = 0 → d y = 0 →
      IsComparable₂ x y → base x = base y → x (base x).1 ≠ y (base x).1) :
    ∃ col, separatesRoots F col := by
  classical
  let col (x : Point) := if d x = 0 then base x else pick (d x)
  refine ⟨col, ?_⟩
  intro x y hx hy hxy hc he
  have eqn : secant (d x + d y) x y = 0 := by simpa [hx, hy] using hs x y (col x).1 he
  by_cases dx : d x = 0
  · by_cases dy : d y = 0
    · exact hbase x y hx hy dx dy hxy (by simpa [col, dx, dy] using hc)
        (by simpa [col, dx] using he)
    · have fy : fits (col x) (d y) := by rw [hc]; simpa [col, dy] using pick_fits dy
      exact secant_ne he hxy fy (by simpa [dx] using eqn)
  · have fx : fits (col x) (d x) := by simpa [col, dx] using pick_fits dx
    have fy : d y = 0 ∨ fits (col x) (d y) := by
      by_cases dy : d y = 0
      · exact Or.inl dy
      · right; rw [hc]; simpa [col, dy] using pick_fits dy
    exact secant_ne he hxy (fits_add_zero_or_fits fx fy) eqn

end Green88QuadricProjectionWitness

#print axioms Green88QuadricProjectionWitness.pick
#print axioms Green88QuadricProjectionWitness.pick_fits
#print axioms Green88QuadricProjectionWitness.separatesRoots
#print axioms Green88QuadricProjectionWitness.quadric_colours
#print axioms Green88QuadricProjectionWitness.sliceSecants
#print axioms Green88QuadricProjectionWitness.extend_colours
