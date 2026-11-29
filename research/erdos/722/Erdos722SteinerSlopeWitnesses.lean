import Erdos722PointCharacterSubgroups
import Erdos722BarycentricBinarySupports

/-! # Affine fields testing one colour on a subspace of base directions -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- The chosen binary component of the affine field is constant along these directions. -/
def Flat (c : Fibre) (U : Submodule (ZMod 2) (Cube d)) (v : Datum d) : Prop :=
  ∀ x∈U,dot c (MaximalMotions.interpolate v x)=dot c (MaximalMotions.interpolate v 0)

def slopeGroup (g : Gauge d) (c : Fibre) (U : Submodule (ZMod 2) (Cube d)) :
    Subgroup (Perm (Fin (4*2^d))) where
  carrier := {p | ∃ v,Flat c U v ∧ pointMap g v=p}
  one_mem' := ⟨0,fun _ _ => by simp [MaximalMotions.interpolate],pointMap_zero g⟩
  mul_mem' := by
    rintro _ _ ⟨v,V,rfl⟩ ⟨w,W,rfl⟩
    refine ⟨v+w,fun x hx => ?_,pointMap_add ..⟩
    change dotHom c (evalAt x (v+w))=dotHom c (evalAt 0 (v+w))
    simp only [map_add]
    exact congrArg₂ (·+·) (V x hx) (W x hx)
  inv_mem' := by
    rintro _ ⟨v,V,rfl⟩
    refine ⟨-v,fun x hx => ?_,?_⟩
    · change dotHom c (evalAt x (-v))=dotHom c (evalAt 0 (-v))
      simp only [map_neg]
      exact congrArg Neg.neg (V x hx)
    · apply eq_inv_of_mul_eq_one_right
      rw [←pointMap_add,add_neg_cancel,pointMap_zero]

theorem field_mem_slope (g : Gauge d) (c : Fibre) (U : Submodule (ZMod 2) (Cube d)) (v : Datum d) :
    pointMap g v ∈ slopeGroup g c U ↔ Flat c U v := by
  constructor
  · rintro ⟨w,hw,eq⟩
    exact (pointMap_injective g eq) ▸ hw
  · exact fun h => ⟨v,h,rfl⟩

def probe (f : Module.Dual (ZMod 2) (Cube d)) (w : Fibre) : Datum d :=
  fun i => f (mark i) • w

theorem interpolate_probe (f : Module.Dual (ZMod 2) (Cube d)) (w : Fibre) (x : Cube d) :
    MaximalMotions.interpolate (probe f w) x=f x • w := by
  have ht : Offset (cubeRule d) (fun y => f y • w) := by
    intro a b c
    change f (a+b+c) • w=_
    simp only [map_add,add_smul]
  exact congrFun (interpolate_unique _ ht) x

theorem interpolate_const (w : Fibre) (x : Cube d) :
    MaximalMotions.interpolate (fun _ => w) x=w := by
  have ht : Offset (cubeRule d) (fun _ => w) := by
    intro a b c
    exact (show ∀ u : Fibre,u=u+u+u by decide) w
  exact congrFun (interpolate_unique _ ht) x

theorem flat_const (c : Fibre) (U : Submodule (ZMod 2) (Cube d)) (w : Fibre) :
    Flat c U (fun _ => w) := by intro x _;rw [interpolate_const,interpolate_const]

theorem separates {c : Fibre} (hc : c≠0) {U V : Submodule (ZMod 2) (Cube d)} (fail : ¬U≤V) :
    ∃ f : Module.Dual (ZMod 2) (Cube d),∃ w : Fibre,
      (∀ x∈V,f x=0) ∧ ¬Flat c U (probe f w) := by
  obtain ⟨x,hx,hv⟩ := Set.not_subset.mp fail
  obtain ⟨f,nz,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  obtain ⟨w,hw⟩ := (show ∀ c : Fibre,c≠0 → ∃ w : Fibre,dot c w=1 by decide) c hc
  refine ⟨f,w,fun y hy => ?_,fun flat => ?_⟩
  · have : f y∈V.map f := Submodule.mem_map_of_mem hy
    rwa [zero,Submodule.mem_bot] at this
  · have r := flat x hx
    have one : f x=1 := (show ∀ a : ZMod 2,a≠0 → a=1 by decide) _ nz
    rw [interpolate_probe,interpolate_probe,one,one_smul,map_zero,zero_smul,hw] at r
    simp [dot] at r

#print axioms field_mem_slope
#print axioms separates
end
end Erdos722.SlopeEdits
