import Erdos133CutMixing

/-! Two-step walks confined to a subset consume surplus whenever they
reach the same endpoint. Cross edges of the ambient graph are arbitrary. -/

open Finset Erdos133WalkDefectNorm Erdos133CutMixing

namespace Erdos133InternalWalkSurplus

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def internal (W : V → V → ℝ) (U : Finset V) (i j : V) :=
  ∑ z∈U,W i z*W z j

theorem degree_in (W : V → V → ℝ) (U : Finset V) (i : V) :
    act W (mark U) i = ∑ j∈U,W i j := by
  simpa only [act,mul_comm] using marked_sum U (W i)

theorem all_internal (W : V → V → ℝ) (symm : ∀ i j,W i j=W j i) (U : Finset V) :
    ∑ i∈U,∑ j∈U,internal W U i j=∑ z∈U,(act W (mark U) z)^2 := by
  simp only [internal,degree_in,pow_two,sum_mul,mul_sum]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [symm i z,mul_comm]

theorem row_loss (W : V → V → ℝ) (D : ℝ) (nonneg : ∀ i j,0 ≤ W i j)
    (row : ∀ i,∑ j,W i j=D) (covers : ∀ i j,1 ≤ square W i j)
    (U T : Finset V) (i : V) (support : ∀ j∈U,j∉T → internal W U i j=0) :
    ∑ j∈U,internal W U i j ≤ (D^2-Fintype.card V)+T.card := by
  have loss (j : V) (hj : j∈U) : internal W U i j-mark T j ≤ square W i j-1 := by
    by_cases hjt : j∈T
    · simp only [mark,if_pos hjt,sub_le_sub_iff_right]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun v _ _ => mul_nonneg (nonneg i v) (nonneg v j))
    · simp only [support j hj hjt,mark,if_neg hjt,sub_zero]
      linarith only [covers i j]
  have bound := (sum_le_sum loss).trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun j _ _ => sub_nonneg.mpr (covers i j)))
  rw [sum_sub_distrib,defect_rows W D row] at bound
  have m := sum_le_sum_of_subset_of_nonneg (f:=mark T) (subset_univ U)
    (fun j _ _ => by simp [mark]; positivity)
  rw [mark_mass] at m
  linarith

theorem average_loss (W : V → V → ℝ) (D : ℝ) (symm : ∀ i j,W i j=W j i)
    (nonneg : ∀ i j,0 ≤ W i j) (row : ∀ i,∑ j,W i j=D)
    (covers : ∀ i j,1 ≤ square W i j) (U : Finset V) (T : V → Finset V) (L : ℝ)
    (sizes : ∀ i∈U,((T i).card:ℝ) ≤ L)
    (support : ∀ i∈U,∀ j∈U,j∉T i → internal W U i j=0) :
    (∑ i∈U,act W (mark U) i)^2 ≤
      (U.card:ℝ)^2*((D^2-Fintype.card V)+L) := by
  have rows (i : V) (hi : i∈U) : (∑ j∈U,internal W U i j) ≤ (D^2-Fintype.card V)+L :=
    (row_loss W D nonneg row covers U (T i) i (support i hi)).trans (by linarith only [sizes i hi])
  have total := sum_le_sum rows
  rw [all_internal W symm U,sum_const,nsmul_eq_mul] at total
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (act W (mark U))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  exact cs.trans ((mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)).trans_eq (by ring))

end Erdos133InternalWalkSurplus
