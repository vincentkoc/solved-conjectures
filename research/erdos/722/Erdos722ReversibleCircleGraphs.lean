import Erdos722TitsGraphNorm

/-! Projective reversal on an anisotropic graph exchanges the origin and
the point at infinity. Reversing the four plane coefficients preserves incidence. -/
namespace Erdos722.OvoidSections
variable {K : Type*} [Field K]
abbrev Label (K : Type*) := Option (K × K)

def onPlane (N : K → K → K) (c u v w : K) : Label K → Prop
  | none => w=0
  | some (x,y) => c+u*x+v*y+w*N x y=0

noncomputable def reversePoint (N : K → K → K) : Label K → Label K := by
  classical
  exact fun z ↦ match z with
    | none => some (0,0)
    | some (x,y) => if N x y=0 then none else some (y/N x y,x/N x y)

theorem reverse_involutive (N : K → K → K) (nz : ∀ x y,N x y=0 ↔ x=0 ∧ y=0)
    (rev : ∀ x y,N x y≠0 → N (y/N x y) (x/N x y)=(N x y)⁻¹) :
    Function.Involutive (reversePoint N) := by
  classical
  have zero := (nz 0 0).mpr ⟨rfl,rfl⟩
  rintro (_|⟨x,y⟩)
  · simp [reversePoint,zero]
  · by_cases h : N x y=0
    · obtain ⟨rfl,rfl⟩ := (nz x y).mp h
      simp [reversePoint,zero]
    · simp [reversePoint,h,rev x y h]

noncomputable def reversing (N : K → K → K) (nz : ∀ x y,N x y=0 ↔ x=0 ∧ y=0)
    (rev : ∀ x y,N x y≠0 → N (y/N x y) (x/N x y)=(N x y)⁻¹) : Equiv.Perm (Label K) :=
  (reverse_involutive N nz rev).toPerm _

theorem reverse_plane (N : K → K → K) (nz : ∀ x y,N x y=0 ↔ x=0 ∧ y=0)
    (rev : ∀ x y,N x y≠0 → N (y/N x y) (x/N x y)=(N x y)⁻¹) (c u v w : K) (z : Label K) :
    onPlane N c u v w (reversePoint N z) ↔ onPlane N w v u c z := by
  classical
  have zero := (nz 0 0).mpr ⟨rfl,rfl⟩
  rcases z with _|⟨x,y⟩
  · simp [onPlane,reversePoint,zero]
  · by_cases h : N x y=0
    · obtain ⟨rfl,rfl⟩ := (nz x y).mp h
      simp [onPlane,reversePoint,zero]
    · simp only [reversePoint,if_neg h,onPlane,rev x y h]
      constructor <;> intro a
      · field_simp [h] at a
        linear_combination a
      · field_simp [h]
        linear_combination a

def shifting (a b s : K) : Equiv.Perm (Label K) :=
  Equiv.optionCongr (show Equiv.Perm (K×K) from
    { toFun := fun (x,y) ↦ (x+a,y+b+s*x)
      invFun := fun (X,Y) ↦ (X-a,Y-b-s*(X-a))
      left_inv := by rintro ⟨x,y⟩; simp; ring
      right_inv := by rintro ⟨x,y⟩; simp; ring })

theorem shifted_plane (N : K → K → K) (a b s l j t : K)
    (shift : ∀ x y,N (x+a) (y+b+s*x)=N x y+l*x+j*y+t) (c u v w : K) (z : Label K) :
    onPlane N c u v w (shifting a b s z) ↔
    onPlane N (c+u*a+v*b+w*t) (u+v*s+w*l) (v+w*j) w z := by
  rcases z with _|⟨x,y⟩
  · rfl
  · change (c+u*(x+a)+v*(y+b+s*x)+w*N (x+a) (y+b+s*x)=0) ↔ _
    rw [shift]
    change _ ↔ (c+u*a+v*b+w*t)+(u+v*s+w*l)*x+(v+w*j)*y+w*N x y=0
    ring_nf

#print axioms onPlane
#print axioms reversePoint
#print axioms reverse_involutive
#print axioms reversing
#print axioms reverse_plane
#print axioms shifting
#print axioms shifted_plane
end Erdos722.OvoidSections
