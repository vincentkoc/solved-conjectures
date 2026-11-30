import Mathlib

/-! Six choices of an omitted coordinate and a sign for real triples. -/

namespace Green88QuadraticGradientColours

abbrev Point := Fin 3 → ℝ

abbrev Colour := Fin 3 × Bool

def signed (s : Bool) (x : ℝ) : ℝ := if s then x else -x

def fits (c : Colour) (g : Point) : Prop :=
  (∀ i, i ≠ c.1 → 0 ≤ signed c.2 (g i)) ∧
    ∃ i, i ≠ c.1 ∧ 0 < signed c.2 (g i)

theorem exists_colour {g : Point} (hg : g ≠ 0) : ∃ c, fits c g := by
  have nz : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
    contrapose! hg
    ext i
    fin_cases i <;> simp_all
  have h : fits (0, true) g ∨ fits (1, true) g ∨ fits (2, true) g ∨
      fits (0, false) g ∨ fits (1, false) g ∨ fits (2, false) g := by
    simp [fits, signed, Fin.forall_fin_succ, Fin.exists_fin_succ]
    grind
  rcases h with h | h | h | h | h | h <;> exact ⟨_, h⟩

theorem signed_add (s : Bool) (x y : ℝ) :
    signed s (x + y) = signed s x + signed s y := by cases s <;> simp [signed, add_comm]

theorem fits_add_zero_or_fits {g h : Point} {c : Colour} (hg : fits c g)
    (hh : h = 0 ∨ fits c h) : fits c (g + h) := by
  rcases hh with rfl | hh
  · simpa using hg
  constructor
  · intro i hi
    simpa [signed_add] using add_nonneg (hg.1 i hi) (hh.1 i hi)
  · obtain ⟨i, hi, hp⟩ := hg.2
    exact ⟨i, hi, by simpa [signed_add] using add_pos_of_pos_of_nonneg hp (hh.1 i hi)⟩

end Green88QuadraticGradientColours

#print axioms Green88QuadraticGradientColours.Point
#print axioms Green88QuadraticGradientColours.Colour
#print axioms Green88QuadraticGradientColours.signed
#print axioms Green88QuadraticGradientColours.fits
#print axioms Green88QuadraticGradientColours.exists_colour
#print axioms Green88QuadraticGradientColours.signed_add
#print axioms Green88QuadraticGradientColours.fits_add_zero_or_fits
