import Green88ComparableSliceSecants

/-! Singular roots share the polar plane of any point off a quadric. -/

namespace Green88PolarSecantSeparation

open Green88QuadraticGradientColours Green88ComparableSliceSecants Arxiv.«1609.08688»

def quadraticSecants (F : Point → ℝ) (d : Point → Point) : Prop :=
  ∀ x y, secant (d x + d y) x y = 2 * (F y - F x)

noncomputable def normal (d : Point → Point) (z x : Point) : Point :=
  if d x = 0 then d z else d x

theorem normal_ne {F : Point → ℝ} {d : Point → Point} (h : quadraticSecants F d)
    {z x : Point} (hz : F z ≠ 0) (hx : F x = 0) : normal d z x ≠ 0 := by
  by_cases hd : d x = 0
  · simp only [normal, hd, if_true]
    intro hdz
    have t := h z x
    simp [hd, hdz, secant, hx] at t
    exact hz (by linarith)
  · simp [normal, hd]

theorem secant_sub (g z x y : Point) :
    secant g x y = secant g z y - secant g z x := by
  simp only [secant, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem separates {F : Point → ℝ} {d : Point → Point} (h : quadraticSecants F d)
    {z x y : Point} {c : Colour} (hx : F x = 0) (hy : F y = 0)
    (fx : fits c (normal d z x)) (fy : fits c (normal d z y))
    (he : x c.1 = y c.1) (hxy : IsComparable₂ x y) : False := by
  by_cases dx : d x = 0
  · by_cases dy : d y = 0
    · have zx := h z x
      have zy := h z y
      simp only [dx, dy, add_zero, hx, hy] at zx zy
      exact secant_ne he hxy (by simpa [normal, dx] using fx)
        ((secant_sub (d z) z x y).trans (by rw [zx, zy]; ring))
    · have nz := secant_ne he hxy (by simpa [normal, dy] using fy)
      exact nz (by simpa [dx, hx, hy] using h x y)
  · have fg : fits c (d x) := by simpa [normal, dx] using fx
    have fh : d y = 0 ∨ fits c (d y) := by
      by_cases dy : d y = 0
      · exact Or.inl dy
      · exact Or.inr (by simpa [normal, dy] using fy)
    exact secant_ne he hxy (fits_add_zero_or_fits fg fh) (by simpa [hx, hy] using h x y)

end Green88PolarSecantSeparation

#print axioms Green88PolarSecantSeparation.quadraticSecants
#print axioms Green88PolarSecantSeparation.normal
#print axioms Green88PolarSecantSeparation.normal_ne
#print axioms Green88PolarSecantSeparation.secant_sub
#print axioms Green88PolarSecantSeparation.separates
