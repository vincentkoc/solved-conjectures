import Green51AdditiveCubicGraphRows

/-! # Trace equations for cubics with linear, quadratic, quartic and octic terms -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def octicPart (a b d e : K) : K →+ K where
  toFun x := a*x+b*x^2+d*x^4+e*x^8
  map_zero' := by simp
  map_add' x y := by ring_nf <;> reduce_mod_char!

theorem normalized_octic (u a b d e h v : K) (nu : u≠0) (nh : h≠0) :
    (v+octicPart a b d e h)/(u*h^3)=
      (v/h^3)/u+((a/u)*(h⁻¹)^2+(b/u)*h⁻¹)+((d/u)*h+(e/u)*h^5) := by
  change (v+(a*h+b*h^2+d*h^4+e*h^8))/(u*h^3)=_
  field_simp [nu,nh] <;> ring

theorem octic_hit (u a b d e z h v : K) (nu : u≠0) (nh : h≠0)
    (odd : Algebra.trace F K 1=1) :
    (∃ x,shear u (octicPart a b d e) z x+shear u (octicPart a b d e) z (x+h)=v) ↔
    Algebra.trace F K ((v/h^3)/u+((a/u)*(h⁻¹)^2+(b/u)*h⁻¹)+((d/u)*h+(e/u)*h^5))=1 := by
  rw [shear_hit u _ z h v nu nh odd,normalized_octic _ _ _ _ _ _ _ nu nh]

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.normalized_octic
#print axioms Green51TwistedGraphs.octic_hit
