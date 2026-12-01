import Erdos722SublinePencilCovariance
import Erdos722PencilInducedLines
import Erdos722FiniteReciprocalRigidity

/-! Two local pencils determine a normalized field automorphism. The two
pencils may come from different proper subfields. -/
namespace Erdos722.SublinePencils
open Matrix OnePoint HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem normalized_pencil_pair (E F : Subfield K) [Fintype E] [Fintype F]
    (ep : E≠⊤) (fp : F≠⊤) (c : E) (c0 : c≠0) (c1 : c≠1) (d : F) (d0 : d≠0) (d1 : d≠1)
    {u : Equiv.Perm (OnePoint K)} (hi : u ∞=∞) (hz : u (↑(0:K))=↑(0:K))
    (h1 : u (↑(1:K))=↑(1:K)) (hu : sendsPencil E u ∞) (hv : sendsPencil F u (↑(0:K))) :
    ∃ e : K ≃+* K,u=fieldLift e := by
  let J : Equiv.Perm (OnePoint K) := MulAction.toPerm (reciprocalChart (0:K))
  let v := (J.trans u).trans J
  have J0 : J (↑(0:K))=∞ := chart_pole 0
  have Ji : J ∞=↑(0:K) := chart_infty 0
  have Jx (x : K) (hx : x≠0) : J (↑x : OnePoint K)=↑(x⁻¹) := by
    simpa only [J,MulAction.toPerm_apply,sub_zero,one_div] using chart_finite hx
  have vi : v ∞=∞ := by
    change J (u (J ∞))=∞
    rw [Ji,hz,J0]
  have vz : v (↑(0:K))=↑(0:K) := by
    change J (u (J (↑(0:K))))=_
    rw [J0,hi,Ji]
  have vp : sendsPencil F v ∞ := sends_trans
    (sends_trans (sends_projective F _ ∞) (show sendsPencil F u (J ∞) from Ji ▸ hv))
    (sends_projective F _ _)
  let f := pencilAddEquiv E ep c c0 c1 u hi hz hu
  let g := pencilAddEquiv F fp d d0 d1 v vi vz vp
  have fu (x : K) : u (↑x)=↑(f x) := affinePart_apply u hi x
  have gv (x : K) : v (↑x)=↑(g x) := affinePart_apply v vi x
  have f1 : f 1=1 := coe_eq_coe.mp ((fu 1).symm.trans h1)
  have hr (x : K) : g x⁻¹=(f x)⁻¹ := by
    by_cases hx : x=0
    · simp [hx]
    apply coe_eq_coe.mp
    rw [←gv]
    change J (u (J (↑(x⁻¹) : OnePoint K)))=↑((f x)⁻¹)
    rw [Jx _ (inv_ne_zero hx),inv_inv,fu x,Jx _ ((map_ne_zero_iff f f.injective).mpr hx)]
  refine ⟨finiteReciprocalEquiv f g hr f1,Equiv.ext fun x ↦ ?_⟩
  cases x with
  | infty => exact hi
  | coe x => exact fu x

#print axioms normalized_pencil_pair
end Erdos722.SublinePencils
