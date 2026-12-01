import Erdos722AffineQuadrangleFrames

/-! The Artin–Schreier class of the product of normalized coefficients
is invariant under changing the affine frame. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]
noncomputable section

theorem changed_coset (F : Frame K) (w : K×K) :
    (F.changed w).1*(F.changed w).2∈coefficients K ↔ w.1*w.2∈coefficients K := by
  let z := (w.1*F.a*F.c+w.2*F.b*F.d+F.b*F.c)/F.det
  have h : (F.changed w).1*(F.changed w).2=w.1*w.2+z^2+z := by
    have nz : F.det≠0 := F.nonzero
    dsimp [Frame.changed,form,z]
    field_simp [nz]
    unfold Frame.det
    ring_nf
    reduce_mod_char!
  rw [h,coefficient_shift]

omit [Fintype K] in
theorem changed_inj (F : Frame K) : Function.Injective F.changed := by
  rintro ⟨A,C⟩ ⟨U,V⟩ eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  have nz : F.det≠0 := F.nonzero
  have s : F.a^2*F.d^2-F.b^2*F.c^2≠0 := by
    have ee : F.a^2*F.d^2-F.b^2*F.c^2=F.det^2 := by
      unfold Frame.det;ring_nf;reduce_mod_char!
    rw [ee];exact pow_ne_zero _ nz
  simp only [form,div_left_inj' nz] at h k
  apply Prod.ext
  · apply mul_left_cancel₀ s
    change _*A=_*U
    linear_combination F.d^2*h-F.b^2*k
  · apply mul_left_cancel₀ s
    change _*C=_*V
    linear_combination F.a^2*k-F.c^2*h

def Frame.formEquiv (F : Frame K) : (K×K) ≃ (K×K) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (changed_inj F))

theorem framed_forms_count (F : Frame K) (u v : K) :
    (univ.filter (fun w : K×K ↦ w.1*w.2∈coefficients K ∧
      form (F.changed w) u v=(F.changed w).1*u+(F.changed w).2*v)).card=
    (frameForms u v).card := by
  classical
  let e := F.formEquiv
  have eq : (univ.filter (fun w : K×K ↦ w.1*w.2∈coefficients K ∧
      form (F.changed w) u v=(F.changed w).1*u+(F.changed w).2*v)).map e.toEmbedding=frameForms u v := by
    ext y
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [mem_map_equiv,mem_filter,framed_condition]
    change (_ ∧ _) ↔ (F.changed w).1*(F.changed w).2∈coefficients K ∧ _
    have apply_e : e w=F.changed w := rfl
    simp only [mem_univ,true_and,Equiv.symm_apply_apply]
    rw [changed_coset,apply_e]
    rfl
  exact (card_map _).symm.trans (congrArg Finset.card eq)

#print axioms changed_coset
#print axioms changed_inj
#print axioms Frame.formEquiv
#print axioms framed_forms_count
end
end Erdos722.EllipsePencil
