import Green51FrobeniusRankCoverCriterion

/-! # linear cancellation of a nonzero power by a free vertical coordinate -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit
open scoped Classical

namespace Green51PowerSubspaceCovers

variable {U V W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

def cancellationSpace (A : U →ₗ[F] W) (B : V →ₗ[F] W) : Submodule F U := B.range.comap A

theorem cancelled_iff (A : U →ₗ[F] W) (B : V →ₗ[F] W) (x : U) :
    (∃ y,A x+B y=0) ↔ x∈cancellationSpace A B := by
  change _ ↔ A x∈B.range
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨-y,by rw [map_neg];exact (eq_neg_of_add_eq_zero_left hy).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨-y,by rw [map_neg,hy,add_neg_cancel]⟩

theorem exists_power_iff {J : Type*} (P : J → U) (A : U →ₗ[F] W) (B : V →ₗ[F] W) :
    (∃ x y,A (P x)+B y=0) ↔ ∃ x,P x∈cancellationSpace A B := by
  simp_rw [cancelled_iff]

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.cancelled_iff
#print axioms Green51PowerSubspaceCovers.exists_power_iff
