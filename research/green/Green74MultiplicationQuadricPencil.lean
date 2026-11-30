import Mathlib

/-! Multiplication quadrics on finite field extensions. -/

namespace Green74MultiplicationQuadricPencil

open Module LinearMap

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Applying a nonzero linear functional to a field product gives a
nondegenerate symmetric bilinear form. -/
theorem nondegenerate (L : F →ₗ[K] K) (hL : L ≠ 0) :
    ((LinearMap.mul K F).compr₂ L).Nondegenerate := by
  have left (x : F) (h : ∀ y : F, L (x*y)=0) : x=0 := by
    by_contra hx
    apply hL
    ext z
    have cancel : x*(z/x)=z := by field_simp
    simpa only [cancel,LinearMap.zero_apply] using h (z/x)
  exact ⟨left,fun x h => left x (fun y => by simpa [mul_comm] using h y)⟩

/-- More than half the extension dimension forces the products of a subspace
to span the entire field. -/
theorem products_span [FiniteDimensional K F] (V H : Submodule K F)
    (big : finrank K F < 2*finrank K V)
    (products : ∀ x ∈ V, ∀ y ∈ V, x*y ∈ H) : H = ⊤ := by
  by_contra hp
  obtain ⟨L,hL,ann⟩ := H.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hp)
  let B : LinearMap.BilinForm K F := (LinearMap.mul K F).compr₂ L
  have nd : B.Nondegenerate := nondegenerate L hL
  have iso : V ≤ B.orthogonal V := by
    intro x hx y hy
    exact ann (products y hy x hx)
  have le := Submodule.finrank_mono iso
  rw [LinearMap.BilinForm.finrank_orthogonal nd V] at le
  have bound := Submodule.finrank_le V
  omega

end Green74MultiplicationQuadricPencil

#print axioms Green74MultiplicationQuadricPencil.nondegenerate
#print axioms Green74MultiplicationQuadricPencil.products_span
