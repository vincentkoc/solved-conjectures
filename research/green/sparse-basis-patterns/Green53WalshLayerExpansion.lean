import Green53CausalLayerScores
import Green51Hadamard

/-! # Integer characters assigned to their highest coordinate layer -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53Threshold
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J] {m : ℕ}

/-- Coordinates that remain below the selected input in each character. -/
def oriented (S : E → Finset J) (v : E → J) (col : J → ℕ) : Prop :=
  ∀ e, v e ∈ S e ∧ ∀ h ∈ S e, h ≠ v e → col h < col (v e)

noncomputable def fiber (v : E → J) (j : J) : Finset E := univ.filter fun e => v e=j

noncomputable def coeff (S : E → Finset J) (v : E → J) (w : Fin m → E → ℤ)
    (x : J → F) (i : Fin m) (j : J) : ℤ :=
  ∑ e ∈ fiber v j, w i e * ∏ h ∈ (S e).erase j, Green51Hadamard.sign (x h)

theorem coeff_earlier (S : E → Finset J) (v : E → J) (col : J → ℕ) (ord : oriented S v col)
    (w : Fin m → E → ℤ) : earlier col (coeff S v w) := by
  classical
  intro x y i j same
  apply sum_congr rfl
  intro e he
  congr 1
  apply prod_congr rfl
  intro h hh
  have which : v e=j := (mem_filter.mp he).2
  rw [same h (which ▸ (ord e).2 h (mem_erase.mp hh).2 (which.symm ▸ (mem_erase.mp hh).1))]

theorem abs_sign_product (U : Finset J) (x : J → F) :
    |∏ h ∈ U, Green51Hadamard.sign (x h)|=1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert h T hh ih =>
    rw [prod_insert hh,abs_mul,ih]
    simp [Green51Hadamard.sign,apply_ite abs]

theorem coeff_bounded (S : E → Finset J) (v : E → J) (w : Fin m → E → ℤ) (D : ℕ)
    (load : ∀ i j, ∑ e ∈ fiber v j, |w i e| ≤ (D:ℤ)) (x : J → F) (i : Fin m) (j : J) :
    -(D:ℤ) ≤ coeff S v w x i j ∧ coeff S v w x i j ≤ D := by
  apply abs_le.mp
  unfold coeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul,abs_sign_product,mul_one] using load i j

theorem spin_as_int (x : F) : spin x=(Green51Hadamard.sign x:ℝ) := by
  by_cases h : x=0 <;> simp [spin,Green51Hadamard.sign,h]
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.oriented
#print axioms Green53SparseFrameReadings.fiber
#print axioms Green53SparseFrameReadings.coeff
#print axioms Green53SparseFrameReadings.coeff_earlier
#print axioms Green53SparseFrameReadings.abs_sign_product
#print axioms Green53SparseFrameReadings.coeff_bounded
#print axioms Green53SparseFrameReadings.spin_as_int
