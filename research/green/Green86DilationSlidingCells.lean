import FormalConjectures.GreensOpenProblems.«86»

/-! Rounding a real dilation into aligned cells loses at most two cells
for the half-open interval used in the pinned question. -/

namespace Green86DilationSlidingCells

open Finset

/-- Unreduced cell number on the real line. -/
noncomputable def cell (n : ℕ) (y : ℝ) : ℤ := ⌊(n:ℝ)*y⌋

theorem two_cells {n : ℕ} (hn : 0 < n) {y t : ℝ}
    (hit : Int.fract (y-t) < 1/(n:ℝ)) :
    cell n y % n = cell n t % n ∨ cell n y % n = (cell n t+1) % n := by
  let q : ℤ := ⌊y-t⌋
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have bounds : (q:ℝ) ≤ y-t ∧ y-t < q+1/(n:ℝ) := by
    constructor
    · exact Int.floor_le _
    · change y-t-(q:ℝ)<_ at hit
      linarith
  have prod := mul_lt_mul_of_pos_left bounds.2 hn'
  have unit : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
  have lo : (cell n t:ℝ)+n*q ≤ (n:ℝ)*y := by
    have ll := Int.floor_le ((n:ℝ)*t)
    have rr := mul_le_mul_of_nonneg_left bounds.1 hn'.le
    unfold cell
    linarith
  have hi : (n:ℝ)*y < (cell n t:ℝ)+n*q+2 := by
    have ll := Int.lt_floor_add_one ((n:ℝ)*t)
    rw [mul_add] at prod
    unfold cell
    linarith
  have le : cell n t+(n:ℤ)*q ≤ cell n y := Int.le_floor.mpr (by push_cast;exact lo)
  have lt : cell n y < cell n t+(n:ℤ)*q+2 := Int.floor_lt.mpr (by push_cast;exact hi)
  have either : cell n y=cell n t+(n:ℤ)*q ∨ cell n y=(cell n t+1)+(n:ℤ)*q := by omega
  rcases either with h|h
  · exact Or.inl (by simp [h,Int.add_emod])
  · exact Or.inr (by rw [h]; simp only [Int.add_mul_emod_self_left])

end Green86DilationSlidingCells

#print axioms Green86DilationSlidingCells.cell
#print axioms Green86DilationSlidingCells.two_cells
