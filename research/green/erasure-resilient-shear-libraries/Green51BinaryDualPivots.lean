import Green51ShearErasureDistance

/-! # Two distinct nonzero binary linear forms are jointly surjective -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51ShearErasureCodes

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem complementary_pivot {φ ψ : Module.Dual F V} (hp : φ≠0) (hq : ψ≠0) (neq : φ≠ψ) :
    ∃ v,φ v=0 ∧ ψ v=1 := by
  classical
  obtain ⟨u,hu⟩ := LinearMap.surjective hp 1
  by_contra! no
  have bit : ∀ z : F,z=0 ∨ z=1 := by decide
  have ker (x : V) (h : φ x=0) : ψ x=0 :=
    (bit (ψ x)).resolve_right (no x h)
  have same : ψ=(ψ u) • φ := by
    ext x
    have zero := ker (x-(φ x) • u) (by simp [hu])
    simpa only [map_sub,map_smul,sub_eq_zero,LinearMap.smul_apply,smul_eq_mul,mul_comm] using zero
  rcases bit (ψ u) with h|h
  · rw [h,zero_smul] at same
    exact hq same
  · rw [h,one_smul] at same
    exact neq same.symm

theorem pair_onto {φ ψ : Module.Dual F V} (hp : φ≠0) (hq : ψ≠0) (neq : φ≠ψ) :
    Function.Surjective (φ.prod ψ) := by
  obtain ⟨u,hu⟩ := LinearMap.surjective hp 1
  obtain ⟨v,hp0,hq1⟩ := complementary_pivot hp hq neq
  rintro ⟨a,b⟩
  refine ⟨a • u+(b-a*(ψ u)) • v,?_⟩
  ext <;> simp [hu,hp0,hq1,smul_eq_mul]

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.complementary_pivot
#print axioms Green51ShearErasureCodes.pair_onto
