import Mathlib

/-! Secants and the two diagonal directions of a modular hyperbola. -/
namespace Green72HyperbolaSecants

variable {K : Type*} [Field K]

theorem determinant_identity {x y z u v w c : K}
    (hx : x*u=c) (hy : y*v=c) (hz : z*w=c) :
    x*y*z*((y-x)*(w-u)-(v-u)*(z-x)) = c*(y-x)*(z-x)*(z-y) := by
  linear_combination y*z*(z-y)*hx - x*z*(z-x)*hy + x*y*(y-x)*hz

theorem repeated_pair {x y z u v w c : K} (hc : c≠0)
    (hx : x*u=c) (hy : y*v=c) (hz : z*w=c)
    (line : (y-x)*(w-u)=(v-u)*(z-x)) :
    (x=y ∧ u=v) ∨ (x=z ∧ u=w) ∨ (y=z ∧ v=w) := by
  have identity := determinant_identity hx hy hz
  rw [line, sub_self, mul_zero] at identity
  have x0 : x≠0 := fun h => hc (by simpa [h] using hx.symm)
  have y0 : y≠0 := fun h => hc (by simpa [h] using hy.symm)
  by_cases xy : x=y
  · subst y
    exact Or.inl ⟨rfl,mul_left_cancel₀ x0 (hx.trans hy.symm)⟩
  by_cases xz : x=z
  · subst z
    exact Or.inr (Or.inl ⟨rfl,mul_left_cancel₀ x0 (hx.trans hz.symm)⟩)
  have yz : z=y := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm xy)))
      (sub_ne_zero.mpr (Ne.symm xz))) (sub_ne_zero.mpr ne) identity.symm
  subst z
  exact Or.inr (Or.inr ⟨rfl,mul_left_cancel₀ y0 (hy.trans hz.symm)⟩)

theorem rising_partner {a b u v : K} (same : u*v=a*b) (line : v-u=b-a) :
    (u=a ∧ v=b) ∨ (u=-b ∧ v=-a) := by
  have product : (u-a)*(u+b)=0 := by linear_combination same-u*line
  rcases mul_eq_zero.mp product with h | h
  · left
    exact ⟨sub_eq_zero.mp h,by linear_combination line+h⟩
  · right
    exact ⟨by linear_combination h,by linear_combination line+h⟩

theorem falling_partner {a b u v : K} (same : u*v=a*b) (line : v+u=b+a) :
    (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  have product : (u-a)*(u-b)=0 := by linear_combination u*line-same
  rcases mul_eq_zero.mp product with h | h
  · left
    exact ⟨sub_eq_zero.mp h,by linear_combination line-h⟩
  · right
    exact ⟨sub_eq_zero.mp h,by linear_combination line-h⟩

#print axioms Green72HyperbolaSecants.determinant_identity
#print axioms Green72HyperbolaSecants.repeated_pair
#print axioms Green72HyperbolaSecants.rising_partner
#print axioms Green72HyperbolaSecants.falling_partner
end Green72HyperbolaSecants
