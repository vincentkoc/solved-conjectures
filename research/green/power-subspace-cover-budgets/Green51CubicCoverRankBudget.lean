import Green51PowerCancellationSubspace

/-! # the dimension cost of the vertical trace and its quotient -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs

namespace Green51PowerSubspaceCovers

theorem dimension_budget {U V W : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (A : U →ₗ[F] W) (B : V →ₗ[F] W) :
    Module.finrank F U+Module.finrank F B.range ≤ Module.finrank F (cancellationSpace A B)+Module.finrank F W := by
  let C := B.range.mkQ.comp A
  have ker : C.ker=cancellationSpace A B := by
    ext x
    change B.range.mkQ (A x)=0 ↔ A x∈B.range
    exact Submodule.Quotient.mk_eq_zero _
  have nul := C.finrank_range_add_finrank_ker
  rw [ker] at nul
  have quot := Submodule.finrank_quotient_add_finrank B.range
  have le := Submodule.finrank_le C.range
  omega

theorem nonzero_vertical {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]
    (u : I → K) (i : I) (nu : u i≠0) : 0 < Module.finrank F (rightMap u 0 0).range := by
  obtain ⟨s,trace⟩ := Algebra.trace_surjective F K 1
  have value : rightMap u 0 0 (s*u i) i=1 := by
    change Algebra.trace F K ((s*u i+0*0+0*0^2)/u i)=1
    simpa [nu] using trace
  have nz : rightMap u 0 0 (s*u i) ≠ 0 := by
    intro hz
    have bad := congrFun hz i
    rw [value] at bad
    exact one_ne_zero bad
  have nontrivial : Nontrivial (rightMap u 0 0).range :=
    ⟨⟨⟨_,⟨s*u i,rfl⟩⟩,0,fun eq => nz (congrArg Subtype.val eq)⟩⟩
  exact Module.finrank_pos

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.dimension_budget
#print axioms Green51PowerSubspaceCovers.nonzero_vertical
