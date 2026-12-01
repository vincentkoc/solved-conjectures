import Erdos722TransversalGridPlane

/-! Coordinates in a scalar plane with its axes chosen along the two
grid lines through the origin. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils ErasedDirections
variable {L : Type*} [Field L]

def point (F : Subfield L) (o u v : L) (z : F×F) : L := o+(z.1:L)*u+(z.2:L)*v

theorem point_injective (F : Subfield L) (o u v : L) (uz : u≠0) (ind : v∉axis F 0 u) :
    Function.Injective (point F o u v) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  change o+(a:L)*u+(b:L)*v=o+(c:L)*u+(d:L)*v at eq
  have second : b=d := by
    by_contra ne
    have nz : (b:L)-(d:L)≠0 := sub_ne_zero.mpr (fun h ↦ ne (Subtype.ext h))
    apply ind
    refine ⟨(c-a)/(b-d),?_⟩
    push_cast
    field_simp
    linear_combination eq
  subst d
  exact Prod.ext (Subtype.ext (mul_right_cancel₀ uz (add_left_cancel (add_right_cancel eq)))) rfl

theorem change_plane_axis (F : Subfield L) (o u v w : L) (inPlane : o+v∈flat F o u w)
    (ind : v∉axis F 0 u) : flat F o u w⊆flat F o u v := by
  obtain ⟨a,b,hv⟩ := inPlane
  have bz : b≠0 := by
    intro hz
    apply ind
    refine ⟨a,?_⟩
    simpa only [hz,Subfield.coe_zero,zero_mul,add_zero,zero_add,add_right_inj] using hv
  have nz : (b:L)≠0 := fun h ↦ bz (Subtype.ext h)
  rintro z ⟨i,j,h⟩
  refine ⟨i-j*a/b,j/b,?_⟩
  push_cast
  field_simp
  linear_combination (b:L)*h-(j:L)*hv

theorem grid_axes_flat {S : Type*} [Field S] (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2)) (c : S) (c0 : c≠0) (c1 : c≠1) :
    let o := g 0 0
    let u := g 1 0-o
    let v := g 0 1-o
    u≠0 ∧ v∉axis F 0 u ∧ ∀ i j : S,g i j∈flat F o u v := by
  let o := g 0 0
  let u := g 1 0-o
  let v := g 0 1-o
  let w := g 1 1-o
  have uz : u≠0 := sub_ne_zero.mpr (fun eq ↦ one_ne_zero (congrArg Prod.fst (inj (a₁:=(1,0)) (a₂:=(0,0)) eq)))
  have ind : v∉axis F 0 u := by
    rintro ⟨a,ha⟩
    have h : g 0 1∈line F (g 0 0) (g 1 0) := ⟨a,by change g 0 1=o+(a:L)*u;change g 0 1-o=0+(a:L)*u at ha;linear_combination ha⟩
    rw [←test.1 0 0 1 zero_ne_one] at h
    obtain ⟨x,hx⟩ := h
    exact zero_ne_one (congrArg Prod.snd (inj (a₁:=(x,0)) (a₂:=(0,1)) hx))
  have inPlane : o+v∈flat F o u w := by
    rw [show o+v=g 0 1 by dsimp [v];ring]
    exact grid_planar F g test c c0 c1 0 1
  exact ⟨uz,ind,fun i j ↦ change_plane_axis F o u v w inPlane ind (grid_planar F g test c c0 c1 i j)⟩

#print axioms point
#print axioms point_injective
#print axioms change_plane_axis
#print axioms grid_axes_flat
end Erdos722.TransversalGrids
