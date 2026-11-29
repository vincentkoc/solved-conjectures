import Green53PhysicalHammingRows

/-! # Decomposing a coordinate relation into its nonempty basis rows -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2

def row_mask {K n : ℕ} (T : Finset (Fin K × Fin n)) (i : Fin K) : Cube n →ₗ[F] F :=
  ∑ j ∈ univ.filter (fun j => (i,j)∈T), LinearMap.proj (R:=F) (φ:=fun _ : Fin n => F) j

theorem row_mask_nonzero {K n : ℕ} (T : Finset (Fin K × Fin n)) {i : Fin K} {j : Fin n}
    (hit : (i,j)∈T) : row_mask T i ≠ 0 := by
  intro zero
  have eval := LinearMap.congr_fun zero (Pi.single j 1)
  have bit : row_mask T i (Pi.single j 1)=1 := by
    simp [row_mask,LinearMap.sum_apply,Pi.single_apply,hit]
  rw [bit,LinearMap.zero_apply] at eval
  exact one_ne_zero eval

theorem relation_rows {K n : ℕ} (b : Fin K → Cube n ≃ₗ[F] Cube n) (T : Finset (Fin K × Fin n)) :
    ∑ z ∈ T, readings b z = ∑ i, (row_mask T i).comp (b i).toLinearMap := by
  classical
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,row_mask]
  calc
    _ = ∑ z : Fin K × Fin n, if z∈T then readings b z x else 0 := by simp [← sum_filter]
    _ = _ := by rw [Fintype.sum_prod_type]; simp [row_mask,readings,sum_filter]

end Green53BasisHoles

#print axioms Green53BasisHoles.row_mask
#print axioms Green53BasisHoles.row_mask_nonzero
#print axioms Green53BasisHoles.relation_rows
