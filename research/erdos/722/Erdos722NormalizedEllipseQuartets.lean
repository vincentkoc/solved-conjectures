import Erdos722BinaryFormPencilCount

/-! In an affine coordinate frame the fourth vertex gives a line in the
space of binary forms. It meets the elliptic coefficient set in half the
field unless the quartet is a parallelogram, when the line is empty. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable section

def frameForms (u v : K) := lineForms (u^2+u) (v^2+v) (u*v)

theorem frame_arc_count {u v : K} (hu : u≠0) (hv : v≠0) (slope : u+v≠1)
    (nonpara : u≠1 ∨ v≠1) : 2*(frameForms u v).card=Fintype.card K := by
  have active (x : K) (hx : x≠0) (h1 : x≠1) : x^2+x≠0 := by
    rw [show x^2+x=x*(x+1) by ring]
    exact mul_ne_zero hx (fun h ↦ h1 ((OvoidSections.char_two_balance _ _).mp h))
  apply line_forms_count (nonpara.imp (active u hu) (active v hv))
  intro deg
  have identity : (u*v)^2+(u^2+u)*(v^2+v)=u*v*(u+v+1) := by ring_nf;reduce_mod_char!
  have dz := (OvoidSections.char_two_balance _ _).mpr deg
  rw [identity] at dz
  exact (mul_ne_zero (mul_ne_zero hu hv) (fun h ↦ slope ((OvoidSections.char_two_balance _ _).mp h))) dz

theorem frame_parallelogram : frameForms (1:K) 1=∅ := by
  classical
  ext w
  simp [frameForms,lineForms,show (1:K)+1=0 from (OvoidSections.char_two_balance _ _).mpr rfl]

theorem framed_condition (A C u v : K) :
    (A,C)∈frameForms u v ↔ A*C∈coefficients K ∧ A*u^2+u*v+C*v^2=A*u+C*v := by
  classical
  simp only [frameForms,lineForms,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    rw [←h]
    ring_nf
    reduce_mod_char!
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    apply (OvoidSections.char_two_balance _ _).mp
    calc _ = (A*u^2+u*v+C*v^2)+(A*u+C*v) := by ring
         _ = 0 := (OvoidSections.char_two_balance _ _).mpr h

#print axioms frameForms
#print axioms frame_arc_count
#print axioms frame_parallelogram
#print axioms framed_condition
end
end Erdos722.EllipsePencil
