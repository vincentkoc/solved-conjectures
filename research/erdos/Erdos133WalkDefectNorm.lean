import Mathlib

/-! A symmetric constant-row-sum walk array with at least one two-step
walk between each pair contracts centered functions by the square root
of the surplus in the squared row sum over the number of vertices. -/

open Finset

namespace Erdos133WalkDefectNorm

variable {V : Type*} [Fintype V]

noncomputable def act (W : V → V → ℝ) (u : V → ℝ) (i : V) := ∑ j,W i j*u j

noncomputable def square (W : V → V → ℝ) (i j : V) := ∑ v,W i v*W v j

theorem adjoint (W : V → V → ℝ) (symm : ∀ i j,W i j=W j i) (u v : V → ℝ) :
    ∑ i,act W u i*v i=∑ i,u i*act W v i := by
  simp only [act,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [symm j i]
  ring

theorem compose (W : V → V → ℝ) (u : V → ℝ) (i : V) :
    act W (act W u) i = act (square W) u i := by
  simp only [act,square,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v _
  ring

theorem defect_rows (W : V → V → ℝ) (D : ℝ) (row : ∀ i,∑ j,W i j=D) (i : V) :
    ∑ j,(square W i j-1)=D^2-(Fintype.card V:ℝ) := by
  simp only [sum_sub_distrib,square,sum_const,card_univ,nsmul_eq_mul,mul_one]
  congr 1
  rw [sum_comm]
  simp only [←mul_sum,row,←sum_mul,pow_two]

theorem defect_symmetric (W : V → V → ℝ) (symm : ∀ i j,W i j=W j i) (i j : V) :
    square W i j = square W j i := by
  apply sum_congr rfl
  intro v _
  rw [symm i v,symm v j]
  ring

theorem kernel_bound (K : V → V → ℝ) (δ : ℝ) (symm : ∀ i j,K i j=K j i)
    (positive : ∀ i j,0 ≤ K i j) (row : ∀ i,∑ j,K i j=δ) (u : V → ℝ) :
    (∑ i,u i*act K u i) ≤ δ*∑ i,u i^2 := by
  have l : (∑ i,∑ j,K i j*(u i)^2)=δ*∑ i,(u i)^2 := by
    simp only [←sum_mul,row,mul_sum]
  have r : (∑ i,∑ j,K i j*(u j)^2)=δ*∑ i,(u i)^2 := by
    rw [sum_comm]
    simp only [←sum_mul,mul_sum,show ∀ j,∑ i,K i j=δ by intro j; simpa only [symm _ j] using row j]
  have both : 2*(∑ i,u i*act K u i) ≤ ∑ i,∑ j,(K i j*(u i)^2+K i j*(u j)^2) := by
    simp only [act,mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith only [mul_nonneg (positive i j) (sq_nonneg (u i-u j))]
  simp only [sum_add_distrib,l,r] at both
  linarith

theorem centered (W : V → V → ℝ) (D : ℝ) (symm : ∀ i j,W i j=W j i)
    (row : ∀ i,∑ j,W i j=D) (covers : ∀ i j,1 ≤ square W i j)
    (u : V → ℝ) (zero : ∑ i,u i=0) :
    ∑ i,(act W u i)^2 ≤ (D^2-(Fintype.card V:ℝ))*∑ i,u i^2 := by
  let K (i j : V) := square W i j-1
  have same (i : V) : act K u i=act (square W) u i := by
    simp only [act,K,sub_mul,one_mul,sum_sub_distrib,zero,sub_zero]
  have bound := kernel_bound K _ (fun i j => by simp only [K,defect_symmetric W symm i j])
    (fun i j => sub_nonneg.mpr (covers i j)) (defect_rows W D row) u
  calc
    _ = ∑ i,u i*act W (act W u) i := by simpa only [pow_two] using adjoint W symm u (act W u)
    _ = ∑ i,u i*act K u i := by simp only [compose,same]
    _ ≤ _ := bound

end Erdos133WalkDefectNorm
