import Green51ShortErasureCodeImage
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Quotient syndrome tests for correction after arbitrary erasures -/

open scoped Pointwise

open Green51FibreBalance Green51ShearErasureCodes
open scoped Classical BigOperators

namespace Green51ShortErasureBudgets

variable {n s d : ℕ}

theorem message_dim (s : ℕ) : Module.finrank F (Messages s)=s := by
  simp [Messages,Bits,Module.finrank_fin_fun]

theorem syndrome_columns {W : Type*} [AddCommGroup W] [Module F W] (Q : Bits n →ₗ[F] W) :
    syndrome (fun j => Q (Pi.basisFun F (Fin n) j))=Q := by
  apply LinearMap.ext
  intro x
  have h := congrArg Q ((Pi.basisFun F (Fin n)).sum_repr x)
  simpa only [map_sum,map_smul,Pi.basisFun_repr,syndrome,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply] using h

theorem quotient_columns (B : Fin n → Bits s) (good : codeDistanceAbove B d) :
    s≤n ∧ ∃ H : Fin n → Bits (n-s), detects H d := by
  classical
  obtain ⟨inj,bound⟩ := (image_distance B d).mp good
  let C := LinearMap.range (encoder B)
  have dim : Module.finrank F C=s := (LinearMap.finrank_range_of_inj inj).trans (message_dim s)
  have add := C.finrank_quotient_add_finrank
  rw [dim,show Module.finrank F (Bits n)=n from Module.finrank_fin_fun F] at add
  have eq : Module.finrank F ((Bits n) ⧸ C)=Module.finrank F (Bits (n-s)) := by
    rw [show Module.finrank F (Bits (n-s))=n-s from Module.finrank_fin_fun F]
    omega
  let E := LinearEquiv.ofFinrankEq ((Bits n) ⧸ C) (Bits (n-s)) eq
  let Q := E.toLinearMap.comp C.mkQ
  refine ⟨by omega,fun j => Q (Pi.basisFun F (Fin n) j),(detects_ker _ _).2 ?_⟩
  rw [syndrome_columns]
  intro x hx non
  apply bound x _ non
  have h : C.mkQ x=0 := E.injective (by simpa [Q] using (show Q x=0 from hx))
  exact (Submodule.Quotient.mk_eq_zero C).mp h

theorem generators_of_checks {b : ℕ} (H : Fin n → Bits b) (good : detects H d) (room : s+b≤n) :
    ∃ B : Fin n → Bits s, codeDistanceAbove B d := by
  let S := syndrome H
  have add := S.finrank_range_add_finrank_ker
  have le : Module.finrank F (LinearMap.range S) ≤ b := (LinearMap.range S).finrank_le.trans_eq (Module.finrank_fin_fun F)
  have size : Module.finrank F (Messages s) ≤ Module.finrank F (LinearMap.ker S) := by
    rw [message_dim]
    rw [show Module.finrank F (Bits n)=n from Module.finrank_fin_fun F] at add
    omega
  obtain ⟨L,inj⟩ := finrank_le_iff_exists_linearMap.mp size
  let A := (LinearMap.ker S).subtype.comp L
  refine ⟨generators A, (image_distance _ d).2 ?_⟩
  rw [encoder_generators]
  refine ⟨Subtype.val_injective.comp inj,?_⟩
  rintro x ⟨φ,rfl⟩ non
  exact (detects_ker H d).mp good _ (L φ).property non

theorem matrix_iff_checks (n s d : ℕ) :
    (∃ B : Fin n → Bits s, codeDistanceAbove B d) ↔ s≤n ∧ ∃ H : Fin n → Bits (n-s), detects H d := by
  constructor
  · rintro ⟨B,good⟩
    exact quotient_columns B good
  · rintro ⟨le,H,good⟩
    exact generators_of_checks H good (by omega)

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.message_dim
#print axioms Green51ShortErasureBudgets.syndrome_columns
#print axioms Green51ShortErasureBudgets.quotient_columns
#print axioms Green51ShortErasureBudgets.generators_of_checks
#print axioms Green51ShortErasureBudgets.matrix_iff_checks
