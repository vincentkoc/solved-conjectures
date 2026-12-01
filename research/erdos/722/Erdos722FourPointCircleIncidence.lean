import Erdos722ClassicalChartCoefficients
import Erdos722AffineAnchorBlocks

/-! Incidence with a circle in a prescribed classical chart agrees with
the normalized quadratic interpolation test on the frame coordinates. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable section

def Covers (F : Frame K) (u v : K) (i : Chart K) : Prop :=
  ∃ B∈design (graph i),F.through B ∧ some (F.point u v)∈B

theorem frame_equation (F : Frame K) (i : Chart K) {B : Finset (Label K)}
    (circ : circle (graph i) B) (h : F.through B) (u v : K) :
    some (F.point u v)∈B ↔
    form (F.changed (weights i)) u v=(F.changed (weights i)).1*u+(F.changed (weights i)).2*v := by
  obtain ⟨a,b,c,eq⟩ := ordinary_equation _ circ (F.affine_block _ circ h)
  let w := weights i
  let W := F.changed w
  let l := (i.1:K)*F.det
  let m := (i.1:K)*(F.x*F.b+F.y*F.a)+a*F.a+b*F.b
  let n := (i.1:K)*(F.x*F.d+F.y*F.c)+a*F.c+b*F.d
  let d := (i.1:K)*form w F.x F.y+a*F.x+b*F.y+c
  have test (s t : K) : some (F.point s t)∈B ↔ l*form W s t+m*s+n*t+d=0 := by
    rw [eq,graph_weights,F.expand]
    have iden : (i.1:K)*(F.det*form W s t+(F.x*F.b+F.y*F.a)*s+
        (F.x*F.d+F.y*F.c)*t+form w F.x F.y)+a*(F.point s t).1+b*(F.point s t).2+c=
          l*form W s t+m*s+n*t+d := by
      dsimp [l,m,n,d,Frame.point];ring
    rw [iden]
  have orig := (test 0 0).mp h.1
  have p := (test 1 0).mp h.2.1
  have q := (test 0 1).mp h.2.2
  simp only [form,zero_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,mul_one,zero_add,add_zero] at orig p q
  have norm : l*form W u v+m*u+n*v+d=l*(form W u v-(W.1*u+W.2*v)) := by
    linear_combination u*p+v*q+(1-u-v)*orig
  have nz : l≠0 := mul_ne_zero i.1.ne_zero F.nonzero
  erw [test,norm,mul_eq_zero,sub_eq_zero]
  exact or_iff_right nz

theorem covers_iff (F : Frame K) (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (u v : K) (i : Chart K) :
    Covers F u v i ↔ form (F.changed (weights i)) u v=
      (F.changed (weights i)).1*u+(F.changed (weights i)).2*v := by
  classical
  constructor
  · rintro ⟨B,hB,fr,mem⟩
    exact (frame_equation F i (by simpa [design] using hB) fr u v).mp mem
  · intro hit
    obtain ⟨B,hB,fr⟩ := F.anchor_exists F.anchor_card (graph_design θ sq i)
    exact ⟨B,hB,fr,(frame_equation F i (by simpa [design] using hB) fr u v).mpr hit⟩

#print axioms Covers
#print axioms frame_equation
#print axioms covers_iff
end
end Erdos722.EllipsePencil
