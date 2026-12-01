import SemimagicCubeLineGaps

/-! A bound on the diameter of the nine roots in a positive semimagic square of distinct cubes. -/

set_option pp.fullNames true

open Finset

namespace MagicSquares.CubeSpacing

private theorem rotate_sum (f : Fin 3 → ℤ) (i : Fin 3) :
    (∑ j, f j) = f i + f (i+1) + f (i+2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Cancelling the intersection of the row and column leaves equal sums of two cubes. -/
theorem paired_cube (x : Fin 3 → Fin 3 → ℤ) (h : ∀ i : Fin 3,
    (∑ j, (x i j)^3) = ∑ j, (x j i)^3) (i : Fin 3) :
    (x i (i+1))^3+(x i (i+2))^3 = (x (i+1) i)^3+(x (i+2) i)^3 := by
  have e := h i
  rw [rotate_sum _ i,rotate_sum _ i] at e
  linarith

/-- A semimagic grid forces a large root-sum difference at some diagonal intersection. -/
theorem diagonal_gap (x : Fin 3 → Fin 3 → ℤ) (inj : x.Injective2)
    (pos : ∀ i j, 0 < x i j) (T : ℤ)
    (rows : ∀ i, (∑ j, (x i j)^3) = T) (cols : ∀ j, (∑ i, (x i j)^3) = T)
    (D : ℤ) (hd : 0 < D)
    (cong : ∀ i : Fin 3, D ∣ x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i)) :
    ∃ i : Fin 3, 2*D ≤ |x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i)| := by
  let δ (i : Fin 3) := x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i)
  have cubes := paired_cube x (fun i => (rows i).trans (cols i).symm)
  have nz (i : Fin 3) : δ i ≠ 0 := by
    intro e
    have hsum := sub_eq_zero.mp e
    have hp := add_pos (pos i (i+1)) (pos i (i+2))
    rcases pair_rigidity hp hsum (cubes i) with a|a
    · have bad := (inj a).1
      fin_cases i <;> contradiction
    · have bad := (inj a).1
      fin_cases i <;> contradiction
  have sum : δ 0 + δ 1 + δ 2 = 0 := by
    simp [δ]
    ring
  rcases three_gaps hd (cong 0) (cong 1) (cong 2) (nz 0) (nz 1) (nz 2) sum with b|b|b
  · exact ⟨0,b⟩
  · exact ⟨1,b⟩
  · exact ⟨2,b⟩

/-- A congruence shared by the root line sums gives an obstruction to a narrow grid. -/
theorem grid_gap (x : Fin 3 → Fin 3 → ℤ) (inj : x.Injective2)
    (R H T D : ℤ) (hr : 0 < R) (hd : 0 < D)
    (within : ∀ i j, R ≤ x i j ∧ x i j ≤ R+H)
    (rows : ∀ i, (∑ j, (x i j)^3) = T) (cols : ∀ j, (∑ i, (x i j)^3) = T)
    (cong : ∀ i : Fin 3, D ∣ x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i)) :
    4*R*D < H^2 := by
  obtain ⟨i,large⟩ := diagonal_gap x inj (fun i j => hr.trans_le (within i j).1) T rows cols D hd cong
  have cubes := paired_cube x (fun i => (rows i).trans (cols i).symm) i
  let a := x i (i+1)-R
  let b := x i (i+2)-R
  let c := x (i+1) i-R
  let d := x (i+2) i-R
  have h (i j) : 0 ≤ x i j-R ∧ x i j-R ≤ H := by have := within i j; omega
  have Hc : (R+a)^3+(R+b)^3=(R+c)^3+(R+d)^3 := by simpa [a,b,c,d] using cubes
  have E : x i (i+1)+x i (i+2)-(x (i+1) i+x (i+2) i) = a+b-(c+d) := by dsimp [a,b,c,d]; ring
  rw [E] at large
  by_cases sign : 0 ≤ a+b-(c+d)
  · rw [abs_of_nonneg sign] at large
    have gap := pair_gap hr (h i (i+1)) (h i (i+2)) (h (i+1) i) (h (i+2) i) Hc
      (show 0 < a+b-(c+d) by omega)
    change 2*R*(a+b-(c+d)) < H^2 at gap
    nlinarith only [gap,mul_le_mul_of_nonneg_left large hr.le]
  · rw [abs_of_neg (lt_of_not_ge sign)] at large
    have gap := pair_gap hr (h (i+1) i) (h (i+2) i) (h i (i+1)) (h i (i+2)) Hc.symm
      (show 0 < c+d-(a+b) by omega)
    change 2*R*(c+d-(a+b)) < H^2 at gap
    nlinarith only [gap,mul_le_mul_of_nonneg_left large hr.le]

/-- In a positive grid of distinct cubes the squared root diameter exceeds 24 times the lower endpoint. -/
theorem ordinary_diameter (x : Fin 3 → Fin 3 → ℤ) (inj : x.Injective2) (R H T : ℤ)
    (hr : 0 < R) (within : ∀ i j, R ≤ x i j ∧ x i j ≤ R+H)
    (rows : ∀ i, (∑ j, (x i j)^3) = T) (cols : ∀ j, (∑ i, (x i j)^3) = T) :
    24*R < H^2 := by
  have e := grid_gap x inj R H T 6 hr (by decide) within rows cols
    (fun i => pair_sum_dvd_six (paired_cube x (fun j => (rows j).trans (cols j).symm) i))
  linarith

end MagicSquares.CubeSpacing

#print axioms MagicSquares.CubeSpacing.diagonal_gap

#print axioms MagicSquares.CubeSpacing.ordinary_diameter
