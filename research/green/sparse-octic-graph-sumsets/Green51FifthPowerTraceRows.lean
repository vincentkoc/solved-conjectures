import Green51TracePairOrthogonality
import Green51GoldForms

/-! # Correlation rows for fifth-power trace observations -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem fourth_trace (x : K) : additive (x^4)=additive x := by
  have sq := (Green51GoldForms.absolute_trace_test (K := K)).1
  change sign (Algebra.trace F K (x^4))=sign (Algebra.trace F K x)
  rw [show x^4=(x^2)^2 by ring,sq,sq]

theorem fourth_sum (f : K → ℤ) : (∑ x : K,f (x^4))=∑ x : K,f x := by
  have sq (g : K → ℤ) : (∑ x : K,g (x^2))=∑ x : K,g x :=
    Equiv.sum_comp (frobeniusEquiv K 2).toEquiv g
  calc _ = ∑ x : K,f ((x^2)^2) := by simp only [←pow_mul]
       _ = ∑ x : K,f (x^2) := sq (fun x => f (x^2))
       _ = _ := sq f

theorem fifth_polar (a h x : K) :
    additive (a*h^4*x+a*h*x^4)=additive ((a^4*h^16+a*h)*x^4) := by
  rw [additive_sum,←fourth_trace (a*h^4*x),←additive_sum]
  congr 1
  ring

theorem fifth_row (a b h : K) :
    (∑ x : K,additive (a*(x+h)^5+b*(x+h))*additive (a*x^5+b*x))=
      additive (a*h^5+b*h)*(if a^4*h^16+a*h=0 then (Fintype.card K:ℤ) else 0) := by
  classical
  have one (x : K) : (a*(x+h)^5+b*(x+h))+(a*x^5+b*x)=
      (a*h^5+b*h)+(a*h^4*x+a*h*x^4) := by ring_nf <;> reduce_mod_char!
  simp_rw [←additive_sum,one,additive_sum (a*h^5+b*h),fifth_polar,←mul_sum]
  congr 1
  exact (fourth_sum (fun y => additive ((a^4*h^16+a*h)*y))).trans (orthogonal _)

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.fourth_trace
#print axioms Green51TwistedGraphs.fourth_sum
#print axioms Green51TwistedGraphs.fifth_polar
#print axioms Green51TwistedGraphs.fifth_row
