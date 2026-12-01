import Green51TracePairOrthogonality
import Green51ReciprocalFourthMoment

/-! # Binary characters of three field-linear observations -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {G : Type*} [AddCommGroup G] [Module F G]

def equation (A C D : K →ₗ[F] G) (p : Kˣ×K) : G := A (p.1:K)+C p.2+D (p.1:K)⁻¹

noncomputable def characterSum (A C D : K →ₗ[F] G) (l : Module.Dual F G) : ℤ :=
  ∑ p : Kˣ×K,sign (l (equation A C D p))

theorem standardized (A C D : K →ₗ[F] G) (l : Module.Dual F G) :
    ∃ a c d : K,characterSum A C D l =
        kloosterman (a,d)*(if c=0 then (Fintype.card K : ℤ) else 0) := by
  classical
  let Q := Algebra.trace F K
  obtain ⟨a,ha⟩ := Green51GoldForms.represent Q (Algebra.trace_ne_zero F K) (l.comp A)
  obtain ⟨c,hc⟩ := Green51GoldForms.represent Q (Algebra.trace_ne_zero F K) (l.comp C)
  obtain ⟨d,hd⟩ := Green51GoldForms.represent Q (Algebra.trace_ne_zero F K) (l.comp D)
  refine ⟨a,c,d,?_⟩
  have term (x : Kˣ) (t : K) :
      sign (l (equation A C D (x,t)))=charPair (a,d) (point x)*additive (c*t) := by
    simp only [equation, map_add,sign_sum]
    change sign ((l.comp A) (x:K))*sign ((l.comp C) t)*sign ((l.comp D) (x:K)⁻¹)=_
    simp only [ha,hc,hd,charPair,point,additive_sum]
    change (additive (a*(x:K))*additive (c*t))*additive (d*(x:K)⁻¹)=_
    ring
  rw [characterSum,Fintype.sum_prod_type]
  simp_rw [term,←mul_sum,orthogonal,←sum_mul]
  rfl

theorem trivial_character (A C D : K →ₗ[F] G) :
    characterSum A C D 0=(Fintype.card Kˣ : ℤ)*(Fintype.card K : ℤ) := by
  classical
  simp [characterSum,sign_zero]

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.standardized
#print axioms Green51QuarticGraphs.trivial_character
