import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Combinatorics.Derangements.Finite

/-! The signed number of derangements, from the rank-one determinant formula. -/
namespace Erdos478.ParityResolved
open Matrix Finset Equiv
open scoped Classical
noncomputable section

/-- This includes the unique derangement of the empty type. -/
theorem signed_derangements (Y : Type*) [Fintype Y] [DecidableEq Y] :
    (∑ g : derangements Y, (Equiv.Perm.sign g.val : ℤ)) =
      (-1 : ℤ)^(Fintype.card Y) * (1-(Fintype.card Y : ℤ)) := by
  let M : Matrix Y Y ℤ := Matrix.of fun i j ↦ if i=j then 0 else 1
  have mat : -M = 1 + replicateCol Unit (fun _ : Y ↦ (-1:ℤ)) *
      replicateRow Unit (fun _ : Y ↦ (1:ℤ)) := by
    ext i j
    by_cases e : i=j <;> simp [M,Matrix.mul_apply,e]
  have h := Matrix.det_one_add_replicateCol_mul_replicateRow (ι:=Unit)
    (fun _ : Y ↦ (-1:ℤ)) (fun _ : Y ↦ (1:ℤ))
  rw [←mat,Matrix.det_neg] at h
  simp [dotProduct] at h
  have val : M.det=(-1:ℤ)^Fintype.card Y*(1-(Fintype.card Y:ℤ)) := by
    calc
      _ = ((-1:ℤ)^Fintype.card Y * (-1:ℤ)^Fintype.card Y)*M.det := by
        rw [←mul_pow]; simp
      _ = _ := by rw [mul_assoc,h];ring
  rw [←val,Matrix.det_apply']
  rw [←sum_subtype (univ.filter (·∈derangements Y)) (by simp) (fun g : Perm Y ↦ (Perm.sign g : ℤ)),sum_filter]
  apply sum_congr rfl
  intro g _
  by_cases hg : g∈derangements Y
  · have hp : (∏ i : Y,M (g i) i)=1 := prod_eq_one fun i _ ↦ by simp [M,hg i]
    simp [hg,hp]
  · obtain ⟨i,hi⟩ : ∃ i : Y,g i=i := by simpa [derangements] using hg
    have hp : (∏ j : Y,M (g j) j)=0 := prod_eq_zero (mem_univ i) (by simp [M,hi])
    simp [hg,hp]

#print axioms signed_derangements
end
end Erdos478.ParityResolved
