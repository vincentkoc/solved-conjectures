import SemimagicCubeDiagonal
import SemimagicCubeProgression

/-! Lower bounds for the length and diameter of an arithmetic progression containing all nine roots. -/

set_option pp.fullNames true

open Finset

namespace MagicSquares.CubeSpacing

/-- In a primitive progression, both its number of steps and its squared index width
are bounded below by the step and the starting point, respectively. -/
theorem progression_grid (a d K T : ℤ) (ha : 0 < a) (hd : 0 < d)
    (cop : IsCoprime a d) (z : Fin 3 → Fin 3 → ℤ) (within : ∀ i j, 0 ≤ z i j ∧ z i j ≤ K)
    (inj : (fun i j => a+d*z i j).Injective2)
    (rows : ∀ i, (∑ j, (a+d*z i j)^3) = T) (cols : ∀ j, (∑ i, (a+d*z i j)^3) = T) :
    let C : ℤ := if (3:ℤ) ∣ d then 2 else 6
    C*d ≤ K ∧ 4*C*a < K^2 := by
  let x (i j : Fin 3) := a+d*z i j
  let C : ℤ := if (3:ℤ) ∣ d then 2 else 6
  have cp : 0 < C := by dsimp [C]; split <;> decide
  have d2 := sq_pos_of_pos hd
  have dp : 0 < C*d^2 := mul_pos cp d2
  have span (i j) : a ≤ x i j ∧ x i j ≤ a+d*K := by
    obtain ⟨hl,hu⟩ := within i j
    exact ⟨le_add_of_nonneg_right (mul_nonneg hd.le hl),add_le_add_right (mul_le_mul_of_nonneg_left hu hd.le) _⟩
  have cong (i : Fin 3) : C*d^2 ∣ x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i) := by
    have e := paired_cube x (fun j => (rows j).trans (cols j).symm) i
    exact root_pair_divisibility _ _ _ _ _ _ cop hd.ne' e
  obtain ⟨i,large⟩ := diagonal_gap x inj (fun i j => ha.trans_le (span i j).1) T rows cols
    (C*d^2) dp cong
  have l1 := span i (i+1)
  have l2 := span i (i+2)
  have l3 := span (i+1) i
  have l4 := span (i+2) i
  have bound : |x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i)| ≤ 2*(d*K) := by
    apply abs_le.mpr
    constructor <;> linarith only [l1.1,l1.2,l2.1,l2.2,l3.1,l3.2,l4.1,l4.2]
  have gap := grid_gap x inj a (d*K) T (C*d^2) ha dp span rows cols cong
  constructor
  · apply (le_of_mul_le_mul_left _ hd)
    nlinarith only [large.trans bound]
  · apply (lt_of_mul_lt_mul_left _ d2.le)
    nlinarith only [gap]

end MagicSquares.CubeSpacing

#print axioms MagicSquares.CubeSpacing.progression_grid
