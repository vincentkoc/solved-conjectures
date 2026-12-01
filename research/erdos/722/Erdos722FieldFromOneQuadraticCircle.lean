import Erdos722AcceptedCircleCentroid
import Erdos722ConjugateCircleBasis
import Erdos722QuadraticReciprocalTrace
import Erdos722SemiaffineStepNormalization
import Erdos722RecoveredFieldCircleImages

/-! On a quadratic plane, any one accepted off-pole circle forces the
field equation in a semiaffine chart. The target may have larger degree. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset OnePoint SublinePencils
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem field_from_one_circle (square : Fintype.card K=Fintype.card E*Fintype.card E) (q : 2<Fintype.card E)
    (σ : E ≃+* F) (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x))
    (cov : ∀ (a : E) (b : K),∃ d : L,∀ x : K,f ((a:K)*x+b)=(σ a:L)*f x+d)
    (A : Finset (OnePoint K)) (hA : A∈design E) (off : ∞∉A) (accepted : A.map u∈design F) :
    ∃ (h : K →+* L) (a b : L),a≠0 ∧ ∀ x : K,f x=a*h x+b := by
  have card := (Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))).1 A hA
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<A.card by rw [card];omega)
  cases p with
  | infty => exact (off hp).elim
  | coe c =>
    obtain ⟨s,z,sn,out,param⟩ := external_param E A hA off c hp
    obtain ⟨a,t,n,ao,conj,rel,span⟩ := conjugate_coordinate E square out
    obtain ⟨g,D,dn,inj,one,scale,rep⟩ := normalize_at_step E F σ f cov c s sn
    have large := (Fintype.card_congr σ.toEquiv) ▸ q
    have center := accepted_centroid E F σ large u f hi hf A off accepted c s z hp sn out param g inj D dn rep
    rw [conj] at center
    obtain ⟨h,eq⟩ := field_of_circle_centroid E F σ g inj one scale a ao t n rel span large center
    exact ⟨h,undo_field_chart h s c sn D dn f (fun x ↦ by rw [eq];exact rep x)⟩

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.field_from_one_circle
