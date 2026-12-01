import Green51AnchoredObservationMass

/-! # The quadratic observations produced by an eighth-power graph term -/

open scoped Pointwise

open Green51FibreBalance Green53PolynomialColours

namespace Green51TwistedGraphs

variable {K V : Type*} [Field K] [CharP K 2] [Algebra F K]
variable [AddCommGroup V] [Module F V]

theorem fifth_difference (a b x : K) :
    ((x+b+a)^5-(x+b)^5)-((x+a)^5-x^5)=a^4*b+a*b^4 := by
  ring_nf <;> reduce_mod_char!

theorem fifth_degree (l : K →ₗ[F] F) : Degree 2 (fun x => l (x^5)) := by
  intro a b x
  simp only [fwdDiff,←map_sub,fifth_difference]

theorem projected_fifth (D E : K →ₗ[F] V) (l : Module.Dual F V) :
    Degree 2 (fun x => l (D (x^5)+E x)) := by
  simp only [map_add]
  exact add_additive (fifth_degree (l.comp D)) (l.comp E).toAddMonoidHom

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.fifth_difference
#print axioms Green51TwistedGraphs.fifth_degree
#print axioms Green51TwistedGraphs.projected_fifth
