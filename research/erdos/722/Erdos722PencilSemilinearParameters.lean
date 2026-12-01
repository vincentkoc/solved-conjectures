import Erdos722PencilBasisTwist

/-! The origin-fixing line permutations have exactly one subfield
automorphism and one ordinary invertible linear map as parameters. -/
namespace Erdos722.SublinePencils
variable {K : Type*} [Field K] {E : Subfield K}
noncomputable section

def linearPart {I : Type*} [Fintype I] (b : Module.Basis I E K) (σ : E ≃+* E)
    (f : K ≃+ K) (hf : ∀ (a : E) (x : K),f ((a:K)*x)=(σ a:K)*f x) : K ≃ₗ[E] K where
  toAddEquiv := (basisTwist b σ).symm.trans f
  map_smul' a y := by
    obtain ⟨x,rfl⟩ := (basisTwist b σ).surjective y
    obtain ⟨a,rfl⟩ := σ.surjective a
    change f ((basisTwist b σ).symm ((σ a:K)*basisTwist b σ x))=(σ a:K)*f ((basisTwist b σ).symm (basisTwist b σ x))
    rw [←basisTwist_scalar,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,hf]

theorem linear_twist_action {I : Type*} [Fintype I] (b : Module.Basis I E K)
    (σ : E ≃+* E) (L : K ≃ₗ[E] K) (a : E) (x : K) :
    L (basisTwist b σ ((a:K)*x))=(σ a:K)*L (basisTwist b σ x) := by
  rw [basisTwist_scalar]
  exact L.map_smul (σ a) _

def scalarParameters {I : Type*} [Fintype I] (b : Module.Basis I E K)
    (z : (E ≃+* E) × (K ≃ₗ[E] K)) : {f : K ≃+ K // preservesLines E f.toEquiv} :=
  ⟨(basisTwist b z.1).trans z.2.toAddEquiv,lines_of_twist _ z.1 (linear_twist_action b z.1 z.2)⟩

theorem scalar_parameters_bijective [Finite E] (ep : E≠⊤) {I : Type*} [Fintype I]
    (b : Module.Basis I E K) : Function.Bijective (scalarParameters b) := by
  constructor
  · rintro ⟨σ,L⟩ ⟨τ,M⟩ he
    let f := (scalarParameters b (σ,L)).val
    have hL (x : K) : f x=L (basisTwist b σ x) := rfl
    have hM (x : K) : f x=M (basisTwist b τ x) := congrArg (fun w ↦ w.val x) he
    obtain ⟨e,_,uniq⟩ := scalar_automorphism ep f (scalarParameters b (σ,L)).property
    have s1 := uniq σ (fun a x ↦ by rw [hL,hL,linear_twist_action])
    have s2 := uniq τ (fun a x ↦ by rw [hM,hM,linear_twist_action])
    have hs := s1.trans s2.symm
    clear s1 s2
    subst τ
    have eq : L=M := LinearEquiv.ext (fun x ↦ by
      obtain ⟨y,rfl⟩ := (basisTwist b σ).surjective x
      exact (hL y).symm.trans (hM y))
    subst M
    rfl
  · rintro ⟨f,hf⟩
    obtain ⟨σ,hs,_⟩ := scalar_automorphism ep f hf
    refine ⟨(σ,linearPart b σ f hs),Subtype.ext (AddEquiv.ext fun x ↦ ?_)⟩
    change f ((basisTwist b σ).symm (basisTwist b σ x))=f x
    rw [AddEquiv.symm_apply_apply]

theorem origin_count [Fintype K] [Fintype E] (ep : E≠⊤) :
    Nat.card {f : K ≃+ K // preservesLines E f.toEquiv} =
      Nat.card (E ≃+* E)*∏ i : Fin (Module.finrank E K), (Fintype.card K-Fintype.card E^i.val) := by
  let b := Module.finBasis E K
  let iso := (Matrix.GeneralLinearGroup.toLin' b).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  rw [←Nat.card_congr (Equiv.ofBijective _ (scalar_parameters_bijective ep b)),Nat.card_prod,
    ←Nat.card_congr iso.toEquiv,Matrix.card_GL_field,←Module.card_eq_pow_finrank (K:=E) (V:=K)]

#print axioms linearPart
#print axioms linear_twist_action
#print axioms scalarParameters
#print axioms scalar_parameters_bijective
#print axioms origin_count
end
end Erdos722.SublinePencils
