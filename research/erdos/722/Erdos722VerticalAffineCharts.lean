import Erdos722LabelledSuzukiCompanions

/-! Vertical affine charts preserve the distinguished point and the affine line pencil. -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
variable {K : Type*} [Field K]

def vertical (t : Kˣ) (u : K) : Label K ≃ Label K :=
  Equiv.optionCongr
    { toFun := fun z : K×K ↦ (z.1,(t:K)*z.2+u*z.1)
      invFun := fun z ↦ (z.1,(z.2-u*z.1)/(t:K))
      left_inv := by rintro ⟨x,y⟩;dsimp;simp [t.ne_zero, mul_comm (t:K)]
      right_inv := by rintro ⟨x,y⟩;dsimp;field_simp;ring }

def pulled (N : K → K → K) (t : Kˣ) (u : K) (x y : K) := N x ((t:K)*y+u*x)

theorem chart_plane (N : K → K → K) (t : Kˣ) (u c a b w : K) (z : Label K) :
    onPlane N c a b w (vertical t u z) ↔ onPlane (pulled N t u) c (a+b*u) (b*t) w z := by
  rcases z with _|⟨x,y⟩
  · rfl
  · change c+a*x+b*((t:K)*y+u*x)+w*_ = 0 ↔ c+(a+b*u)*x+b*t*y+w*_ = 0
    unfold pulled
    ring_nf

#print axioms vertical
#print axioms pulled
#print axioms chart_plane
end Erdos722.InversivePacking
