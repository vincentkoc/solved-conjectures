import Green53WalshLayerExpansion

/-! # Character expansion of the coordinates of a binary basis -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

/-- The input coordinates seen by one output coordinate of a binary chart. -/
noncomputable def rowSupport (b : (J → F) ≃ₗ[F] (J → F)) (j : J) : Finset J :=
  univ.filter fun h => b (Pi.single h 1) j ≠ 0

theorem row_evaluation (b : (J → F) ≃ₗ[F] (J → F)) (x : J → F) (j : J) :
    b x j = ∑ h∈rowSupport b j, x h := by
  classical
  have expand : ∑ h:J, x h • Pi.single h (1:F) = x := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [mul_ite]
  have out := congrArg (fun y:J → F => b y j) expand
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at out
  rw [←out,rowSupport,sum_filter]
  apply sum_congr rfl
  intro h _
  have bit : ∀ a:F, a=0 ∨ a=1 := by decide
  rcases bit (b (Pi.single h 1) j) with hval|hval <;> simp [hval]

theorem row_nonempty (b : (J → F) ≃ₗ[F] (J → F)) (j : J) : (rowSupport b j).Nonempty := by
  classical
  by_contra! empty
  have r := row_evaluation b (b.symm (fun _ => 1)) j
  simp [empty] at r

theorem sign_row (b : (J → F) ≃ₗ[F] (J → F)) (x : J → F) (j : J) :
    Green51Hadamard.sign (b x j)= ∏ h∈rowSupport b j,Green51Hadamard.sign (x h) := by
  classical
  rw [row_evaluation]
  generalize rowSupport b j = T
  induction T using Finset.induction_on with
  | empty => simp [Green51Hadamard.sign]
  | @insert h T hh ih => simp [hh,Green51Hadamard.sign_add,ih]
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.rowSupport
#print axioms Green53SparseFrameReadings.row_evaluation
#print axioms Green53SparseFrameReadings.row_nonempty
#print axioms Green53SparseFrameReadings.sign_row
