import Green51OcticTraceReduction
import Green51FifthPowerObservation
import Green51QuarticTraceObservations

/-! # The polynomial, reciprocal and vertical observations in an octic graph family -/

open scoped Pointwise

open Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs Green53PolynomialColours

namespace Green51TwistedGraphs

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def polynomialPart (u d e : I → K) (x : K) : I → F :=
  reciprocalMap u e (x^5)+reciprocalMap u d x

theorem observation_degree (u d e : I → K) (l : Module.Dual F (I → F)) :
    Degree 2 (fun x => l (polynomialPart u d e x)) :=
  projected_fifth _ _ l

theorem observation_at_zero (u d e : I → K) : polynomialPart u d e 0=0 := by
  simp [polynomialPart]

theorem observation_row (u a b d e : I → K) (h t : K) (i : I) :
    ((polynomialPart u d e h+leftMap u b a h⁻¹)+rightMap u b a t) i=
      Algebra.trace F K (t/u i+((a i/u i)*(h⁻¹)^2+(b i/u i)*h⁻¹)+((d i/u i)*h+(e i/u i)*h^5)) := by
  have rmap (w : I → K) (y : K) : (reciprocalMap u w y) i=Algebra.trace F K ((w i/u i)*y) := rfl
  have left (y : K) : (leftMap u b a y) i=Algebra.trace F K ((0+b i*y+a i*y^2)/u i) := rfl
  have right (y : K) : (rightMap u b a y) i=Algebra.trace F K ((y+b i*0+a i*0^2)/u i) := rfl
  simp only [polynomialPart,Pi.add_apply,rmap,left,right]
  rw [←map_add,←map_add,←map_add]
  congr 1
  simp only [div_eq_mul_inv]
  ring

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.observation_degree
#print axioms Green51TwistedGraphs.observation_at_zero
#print axioms Green51TwistedGraphs.observation_row
