import Green51ReciprocalCharacterSlice
import Green51CubicOmissionCoordinates

/-! # Trace conditions for a quartic graph difference -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def quartic (d u b a z x : K) := cubic u b a z x+d*x^4

theorem displaced (d u b a z x h : K) :
    quartic d u b a z x+quartic d u b a z (x+h) =
      cubic u b a z x+cubic u b a z (x+h)+d*h^4 := by
  unfold quartic
  ring_nf <;> reduce_mod_char!

theorem quartic_hit (d u b a z h v : K) (nu : u≠0) (nh : h≠0)
    (odd : Algebra.trace F K 1=1) :
    (∃ x,quartic d u b a z x+quartic d u b a z (x+h)=v) ↔
      Algebra.trace F K ((v/h^3+b*h⁻¹+a*(h⁻¹)^2+d*h)/u)=1 := by
  have flip (s : K) : s+d*h^4=v ↔ s=v+d*h^4 := by
    constructor <;> intro eq
    · rw [←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · rw [eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp_rw [displaced,flip]
  rw [trace_hit_iff u b a z h (v+d*h^4) nu nh odd]
  congr 3
  field_simp
  <;> ring

variable {I : Type*}
noncomputable def reciprocalMap (u d : I → K) : K →ₗ[F] (I → F) :=
  LinearMap.pi (fun i => (Algebra.trace F K).comp (LinearMap.mulLeft F (d i/u i)))

noncomputable def leftMap (u b a : I → K) : K →ₗ[F] (I → F) :=
  (phases u b a).comp (LinearMap.inl F K K)

noncomputable def rightMap (u b a : I → K) : K →ₗ[F] (I → F) :=
  (phases u b a).comp (LinearMap.inr F K K)

theorem row_equation (u b a d : I → K) (s : Kˣ) (t : K) (i : I) :
    equation (leftMap u b a) (rightMap u b a) (reciprocalMap u d) (s,t) i =
      Algebra.trace F K ((t+b i*(s:K)+a i*(s:K)^2+d i*(s:K)⁻¹)/u i) := by
  change Algebra.trace F K ((0+b i*(s:K)+a i*(s:K)^2)/u i)+
    Algebra.trace F K ((t+b i*0+a i*0^2)/u i)+
    Algebra.trace F K ((d i/u i)*(s:K)⁻¹)=_
  rw [←map_add,←map_add]
  congr 1
  simp only [div_eq_mul_inv]
  ring

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.displaced
#print axioms Green51QuarticGraphs.quartic_hit
#print axioms Green51QuarticGraphs.row_equation
