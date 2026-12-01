import Mathlib
import FormalConjectures.ErdosProblems.«722»

/-! The Suzuki–Tits norm and the two identities used by the coordinate
action on its graph. The field endomorphism has square equal to Frobenius. -/
namespace Erdos722.OvoidSections
variable {K : Type*} [Field K] [CharP K 2]
def titsNorm (θ : K →+* K) (x y : K) := θ x*x^2+x*y+θ y

theorem tits_zero (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (x y : K) :
    titsNorm θ x y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    have aux : y*(y+θ x*x)=θ (titsNorm θ x y)+θ x*titsNorm θ x y := by
      simp only [titsNorm,map_add,map_mul,map_pow,sq]
      ring_nf
      reduce_mod_char!
    rw [h,map_zero,mul_zero,add_zero] at aux
    have yy : y=0 := by
      rcases mul_eq_zero.mp aux with v|v
      · exact v
      · have eq : y=θ x*x := by
          apply add_right_cancel (b:=θ x*x)
          rw [v,CharTwo.add_self_eq_zero]
        have b : titsNorm θ x y=θ y := by
          unfold titsNorm
          rw [eq]
          ring_nf
          reduce_mod_char!
        exact θ.injective ((b.symm.trans h).trans (map_zero θ).symm)
    have xx : θ x=0 ∨ x^2=0 := mul_eq_zero.mp (by simpa [titsNorm,yy] using h : θ x*x^2=0)
    refine ⟨?_,yy⟩
    rcases xx with a|a
    · exact θ.injective (a.trans (map_zero θ).symm)
    · exact pow_eq_zero_iff (by decide : 2≠0) |>.mp a
  · rintro ⟨rfl,rfl⟩
    simp [titsNorm]

theorem tits_shift (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (a b x y : K) :
    titsNorm θ (x+a) (y+b+θ a*x)=
      titsNorm θ x y+(b+a*θ a)*x+a*y+titsNorm θ a b := by
  simp only [titsNorm,map_add,map_mul,sq]
  ring_nf
  reduce_mod_char!

theorem tits_reversal_product (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (x y : K) :
    θ y*y^2+x*y*θ (titsNorm θ x y)+θ x*(titsNorm θ x y)^2=
      (titsNorm θ x y)*θ (titsNorm θ x y) := by
  simp only [titsNorm,map_add,map_mul,map_pow,sq]
  ring_nf
  reduce_mod_char!

theorem tits_reversal (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) {x y : K}
    (hn : titsNorm θ x y≠0) :
    titsNorm θ (y/titsNorm θ x y) (x/titsNorm θ x y)=(titsNorm θ x y)⁻¹ := by
  let n := titsNorm θ x y
  have en : θ n≠0 := fun e ↦ hn (θ.injective (e.trans (map_zero θ).symm))
  have h := tits_reversal_product θ sq x y
  change θ y*y^2+x*y*θ n+θ x*n^2=n*θ n at h
  change θ (y/n)*(y/n)^2+(y/n)*(x/n)+θ (x/n)=n⁻¹
  rw [map_div₀,map_div₀]
  have nn : n≠0 := hn
  field_simp [nn,en]
  linear_combination h

#print axioms titsNorm
#print axioms tits_zero
#print axioms tits_shift
#print axioms tits_reversal_product
#print axioms tits_reversal
end Erdos722.OvoidSections
