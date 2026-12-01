import Erdos722TitsGraphNorm

/-! A field with a Tits endomorphism has no primitive cube root of unity.
The symmetric anisotropic binary quadratic form gives the companion elliptic graph. -/
namespace Erdos722.OvoidSections
variable {K : Type*} [Field K] [CharP K 2]

def classicalNorm (x y : K) := x^2+x*y+y^2

theorem no_cube_root (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (t : K) : t^2+t+1≠0 := by
  intro h
  have hh : (θ t)^2+θ t+1=0 := by simpa using congrArg θ h
  have fact : (θ t+t)*(θ t+(t+1))=0 := by
    calc
      _ = ((θ t)^2+θ t+1)+(t^2+t+1) := by ring_nf; reduce_mod_char!
      _ = 0 := by rw [h,hh,add_zero]
  have flip : θ (θ t)=t := by
    rcases mul_eq_zero.mp fact with eq|eq
    · have v : θ t=t := by apply add_right_cancel (b:=t);rw [eq,CharTwo.add_self_eq_zero]
      rw [v,v]
    · have v : θ t=t+1 := by apply add_right_cancel (b:=t+1);rw [eq,CharTwo.add_self_eq_zero]
      rw [v,map_add,map_one,v]
      ring_nf
      reduce_mod_char!
  have same : t^2=t := (sq t).symm.trans flip
  rw [same,CharTwo.add_self_eq_zero,zero_add] at h
  exact one_ne_zero h

theorem classical_zero (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (x y : K) :
    classicalNorm x y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    by_cases hx : x=0
    · subst x
      exact ⟨rfl,by simpa [classicalNorm] using h⟩
    · exfalso
      apply no_cube_root θ sq (y/x)
      field_simp
      unfold classicalNorm at h
      linear_combination h
  · rintro ⟨rfl,rfl⟩
    simp [classicalNorm]

theorem classical_shift (a b x y : K) :
    classicalNorm (x+a) (y+b)=classicalNorm x y+b*x+a*y+classicalNorm a b := by
  unfold classicalNorm
  ring_nf
  reduce_mod_char!

omit [CharP K 2] in
theorem classical_reversal {x y : K} (nz : classicalNorm x y≠0) :
    classicalNorm (y/classicalNorm x y) (x/classicalNorm x y)=(classicalNorm x y)⁻¹ := by
  let n := classicalNorm x y
  have hn : n≠0 := nz
  change (y/n)^2+(y/n)*(x/n)+(x/n)^2=n⁻¹
  field_simp
  dsimp [n,classicalNorm]
  ring

#print axioms classicalNorm
#print axioms no_cube_root
#print axioms classical_zero
#print axioms classical_shift
#print axioms classical_reversal
end Erdos722.OvoidSections
