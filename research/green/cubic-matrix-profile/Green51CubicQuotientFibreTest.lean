import Mathlib

/-! # the two ways a linear fibre can avoid every nonzero input -/

open scoped Pointwise

namespace Green51CubicMatrixProfile

variable {F U V W : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem fibre_to_quotient (A : U →ₗ[F] W) (B : V →ₗ[F] W) (c : W) (s : U) :
    (∃ t : V, A s+B t=c) ↔ B.range.mkQ (A s)=B.range.mkQ c := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [map_add]
    have z : B.range.mkQ (B t)=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨t,rfl⟩
    rw [z,add_zero]
  · intro eq
    have z : B.range.mkQ (c-A s)=0 := by rw [map_sub,eq,sub_self]
    obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp z
    exact ⟨t,by rw [ht]; abel⟩

theorem avoids_nonzero (C : U →ₗ[F] W) (y : W) :
    (∀ x : U,C x=y → x=0) ↔
      (y=0 → Function.Injective C) ∧ (y≠0 → y∉C.range) := by
  constructor
  · intro h
    constructor
    · rintro rfl x x' eq
      exact sub_eq_zero.mp (h (x-x') (by rw [map_sub,eq,sub_self]))
    · intro nz
      rintro ⟨x,hx⟩
      have eq := h x hx
      exact nz (by simpa [eq] using hx.symm)
  · rintro ⟨inj,miss⟩ x hx
    by_cases zero : y=0
    · exact inj zero (by simpa [zero] using hx)
    · exact (miss zero ⟨x,hx⟩).elim

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.fibre_to_quotient
#print axioms Green51CubicMatrixProfile.avoids_nonzero
