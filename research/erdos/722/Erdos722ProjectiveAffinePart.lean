import Erdos722TwoPencilRigidity
import Erdos722FoldedCoverCardinalities

/-! Reading a projective semilinear map in a chart fixing infinity. -/
namespace Erdos722.SublinePencils
open Matrix OnePoint Finset HoleGeometry FoldedSystems
variable {K : Type*} [Field K] [DecidableEq K]
def projectiveSemilinear (u : Equiv.Perm (OnePoint K)) : Prop :=
  ∃ (g : GL (Fin 2) K) (e : K ≃+* K),∀ p,u p=g • fieldLift e p

theorem projective_post {u : Equiv.Perm (OnePoint K)} (g : GL (Fin 2) K)
    (h : projectiveSemilinear u) : projectiveSemilinear (u.trans (MulAction.toPerm g)) := by
  obtain ⟨a,e,he⟩ := h
  exact ⟨g*a,e,fun p ↦ by change g • u p=(g*a) • fieldLift e p; rw [he,mul_smul]⟩

theorem projective_affine_chart (f : Equiv.Perm K) :
    projectiveSemilinear f.optionCongr ↔ semiaffine f := by
  constructor
  · rintro ⟨g,e,eq⟩
    have gi : g • (∞ : OnePoint K)=∞ := (eq ∞).symm
    have c := smul_infty_eq_self_iff.mp gi
    have d : g 1 1≠0 := fun h ↦ g.det_ne_zero (by simp [det_fin_two,c,h])
    have a : g 0 0≠0 := fun h ↦ g.det_ne_zero (by simp [det_fin_two,c,h])
    refine ⟨g 0 0/g 1 1,g 0 1/g 1 1,e,div_ne_zero a d,fun x ↦ ?_⟩
    have hh := eq (↑x)
    change (↑(f x) : OnePoint K)=g • (↑(e x) : OnePoint K) at hh
    simp [smul_some_eq_ite,c,d] at hh
    rw [hh]
    ring
  · rintro ⟨a,b,e,ha,he⟩
    let M : Matrix (Fin 2) (Fin 2) K := !![a,b;0,1]
    let g := GeneralLinearGroup.mkOfDetNeZero M (by simpa [M,det_fin_two] using ha)
    refine ⟨g,e,fun p ↦ ?_⟩
    cases p with
    | infty => change (∞ : OnePoint K)=g • ∞;simp [g,M,smul_infty_eq_ite]
    | coe x => change (↑(f x) : OnePoint K)=g • (↑(e x) : OnePoint K);simp [g,M,he,smul_some_eq_ite]

#print axioms projectiveSemilinear
#print axioms projective_post
#print axioms projective_affine_chart
end Erdos722.SublinePencils
