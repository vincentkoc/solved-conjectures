import Mathlib

/-! The monomial index counts for real lines and cubics in the affine plane. -/
namespace Green69PlaneDegreeDimension
open MvPolynomial Module

noncomputable abbrev Plane (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d
abbrev Shape (d : ℕ) := {e : Fin (d+1) × Fin (d+1) // (e.1:ℕ)+e.2 ≤ d}
abbrev Exponents (d : ℕ) := {m : Fin 2 →₀ ℕ // m.sum (fun _ e => e) ≤ d}

theorem weight (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e)=m 0+m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]

noncomputable def shapeEquiv (d : ℕ) : Exponents d ≃ Shape d where
  toFun m := by
    have h := m.2
    rw [weight] at h
    exact ⟨(⟨m.val 0,by omega⟩,⟨m.val 1,by omega⟩),h⟩
  invFun e := ⟨Finsupp.equivFunOnFinite.symm ![(e.val.1:ℕ),(e.val.2:ℕ)],by
    rw [weight]
    simpa using e.2⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv e := by apply Subtype.ext;rfl

theorem dimension (d : ℕ) : finrank ℝ (Plane d)=Fintype.card (Shape d) := by
  let b : Basis (Shape d) ℝ (Plane d) :=
    (basisRestrictSupport ℝ {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ d}).reindex (shapeEquiv d)
  exact finrank_eq_card_basis b

theorem degree_one : finrank ℝ (Plane 1)=3 := (dimension 1).trans (by decide)
theorem degree_three : finrank ℝ (Plane 3)=10 := (dimension 3).trans (by decide)

#print axioms Green69PlaneDegreeDimension.Plane
#print axioms Green69PlaneDegreeDimension.Shape
#print axioms Green69PlaneDegreeDimension.Exponents
#print axioms Green69PlaneDegreeDimension.weight
#print axioms Green69PlaneDegreeDimension.shapeEquiv
#print axioms Green69PlaneDegreeDimension.dimension
#print axioms Green69PlaneDegreeDimension.degree_one
#print axioms Green69PlaneDegreeDimension.degree_three
end Green69PlaneDegreeDimension
