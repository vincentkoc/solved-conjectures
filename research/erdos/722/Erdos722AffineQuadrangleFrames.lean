import Erdos722NormalizedEllipseQuartets

/-! An affine frame writes any labelled affine point in unique coordinates.
Pulling back a normalized quadratic form changes it by a nonzero factor
and an affine function. -/
namespace Erdos722.EllipsePencil
open Finset
variable {K : Type*} [Field K] [CharP K 2]

structure Frame (K : Type*) [Field K] where
  x : K
  y : K
  a : K
  b : K
  c : K
  d : K
  nonzero : a*d+b*c≠0

def Frame.det (F : Frame K) := F.a*F.d+F.b*F.c

def Frame.point (F : Frame K) (u v : K) : K×K :=
  (F.x+F.a*u+F.c*v,F.y+F.b*u+F.d*v)

def form (w : K×K) (x y : K) := w.1*x^2+x*y+w.2*y^2

def Frame.changed (F : Frame K) (w : K×K) : K×K :=
  (form w F.a F.b/F.det,form w F.c F.d/F.det)

theorem Frame.coordinates (F : Frame K) (z : K×K) : ∃ u v, F.point u v=z := by
  obtain ⟨X,Y⟩ := z
  refine ⟨(F.d*(X-F.x)-F.c*(Y-F.y))/F.det,
    (F.a*(Y-F.y)-F.b*(X-F.x))/F.det,?_⟩
  have hh : F.det≠0 := F.nonzero
  apply Prod.ext <;> dsimp [Frame.point] <;> field_simp [hh] <;>
    unfold Frame.det <;> ring_nf <;> reduce_mod_char!

theorem Frame.point_inj (F : Frame K) {u v U V : K} (eq : F.point u v=F.point U V) :
    u=U ∧ v=V := by
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  have nz : F.a*F.d-F.b*F.c≠0 := by simpa only [CharTwo.sub_eq_add] using F.nonzero
  constructor
  · apply (mul_left_cancel₀ nz)
    linear_combination F.d*e-F.c*f
  · apply (mul_left_cancel₀ nz)
    linear_combination F.a*f-F.b*e

theorem Frame.expand (F : Frame K) (w : K×K) (u v : K) :
    form w (F.point u v).1 (F.point u v).2=
    F.det*form (F.changed w) u v+
      (F.x*F.b+F.y*F.a)*u+(F.x*F.d+F.y*F.c)*v+form w F.x F.y := by
  have eq : F.det≠0 := F.nonzero
  simp only [Frame.changed,form,Frame.point]
  field_simp [eq]
  unfold Frame.det
  ring_nf
  reduce_mod_char!

#print axioms Frame
#print axioms Frame.coordinates
#print axioms Frame.point_inj
#print axioms Frame.expand
end Erdos722.EllipsePencil
