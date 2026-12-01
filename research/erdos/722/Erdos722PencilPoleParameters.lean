import Erdos722SublinePencilCovariance

/-! Count qualifying permutations by the image of infinity. Each fiber is
identified with the affine chart by one fixed projectivity. -/
namespace Erdos722.SublinePencils
open OnePoint Matrix HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K]
noncomputable section

def extendAffine (f : Equiv.Perm K) : Equiv.Perm (OnePoint K) := f.optionCongr

def poleSection : OnePoint K → GL (Fin 2) K
  | ∞ => 1
  | (x : K) => (reciprocalChart x)⁻¹

theorem poleSection_apply (t : OnePoint K) : poleSection t • (∞ : OnePoint K)=t := by
  cases t with
  | infty => exact one_smul _ _
  | coe x => exact inv_smul_eq_iff.mpr (chart_pole x).symm

def poleParameters (P : Equiv.Perm (OnePoint K) → Prop)
    (post : ∀ (u : Equiv.Perm (OnePoint K)) (g : GL (Fin 2) K),P u → P (u.trans (MulAction.toPerm g)))
    (z : OnePoint K × {f : Equiv.Perm K // P (extendAffine f)}) :
    {u : Equiv.Perm (OnePoint K) // P u} :=
  ⟨(extendAffine z.2.val).trans (MulAction.toPerm (poleSection z.1)),post _ _ z.2.property⟩

theorem pole_parameters_bijective (P : Equiv.Perm (OnePoint K) → Prop)
    (post : ∀ (u : Equiv.Perm (OnePoint K)) (g : GL (Fin 2) K),P u → P (u.trans (MulAction.toPerm g))) :
    Function.Bijective (poleParameters P post) := by
  constructor
  · rintro ⟨a,f⟩ ⟨b,g⟩ he
    have eq (p : OnePoint K) : poleSection a • extendAffine f.val p=poleSection b • extendAffine g.val p :=
      congrArg (fun w ↦ w.val p) he
    have ab := eq ∞
    change poleSection a • ∞=poleSection b • ∞ at ab
    rw [poleSection_apply,poleSection_apply] at ab
    subst b
    have fg : f=g := Subtype.ext (Equiv.ext fun x ↦
      coe_eq_coe.mp ((MulAction.injective _ ) (eq (↑x))))
    subst g
    rfl
  · rintro ⟨u,hu⟩
    let a := u ∞
    let g := poleSection a
    let v := u.trans (MulAction.toPerm g⁻¹)
    have hi : v ∞=∞ := inv_smul_eq_iff.mpr (poleSection_apply a).symm
    let f := affinePart v hi
    have eq : extendAffine f=v := by
      apply Equiv.ext
      intro x
      cases x with
      | infty => exact hi.symm
      | coe x => exact (affinePart_apply v hi x).symm
    have hf : P (extendAffine f) := eq.symm ▸ post u g⁻¹ hu
    refine ⟨(a,⟨f,hf⟩),Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
    change g • extendAffine f x=u x
    rw [eq]
    exact smul_inv_smul g (u x)

#print axioms extendAffine
#print axioms poleSection
#print axioms poleSection_apply
#print axioms poleParameters
#print axioms pole_parameters_bijective
end
end Erdos722.SublinePencils
