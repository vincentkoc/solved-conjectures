import Green41NineStripeEscape

/-! # Two private points for the stripe orbits at width two sevenths -/

namespace Green41PrivateStripeWitnesses

open Complex Green41NinePyjamaDirections Green41RotatedStripeProjection Green41PyjamaPhaseRows
open scoped ComplexConjugate

def Private (i j : Fin 3) (x : ℂ) : Prop :=
  ∀ a b : Fin 3, Near (2/7) (proj (normal a b) x) → (a,b)=(i,j)

theorem radicals :
    1414/1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415/1000 ∧
    1732/1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733/1000 ∧
    2449/1000 < Real.sqrt 6 ∧ Real.sqrt 6 < 2450/1000 ∧
    Real.sqrt 2*Real.sqrt 3=Real.sqrt 6 := by
  refine ⟨Real.lt_sqrt_of_sq_lt ?_,(Real.sqrt_lt' ?_).mpr ?_,Real.lt_sqrt_of_sq_lt ?_,
    (Real.sqrt_lt' ?_).mpr ?_,Real.lt_sqrt_of_sq_lt ?_,(Real.sqrt_lt' ?_).mpr ?_,?_⟩ <;>
    norm_num
  rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem by_gaps (i : Fin 3) (x : ℂ) (f : Fin 3 → Fin 3 → ℤ)
    (h : ∀ a b, (a,b)≠(i,0) → 2/7<proj (normal a b) x-(f a b:ℝ) ∧
      proj (normal a b) x-(f a b:ℝ)<1-2/7) : Private i 0 x := by
  intro a b near
  by_contra ne
  exact Green41NineStripeEscape.gap (f a b) (h a b ne).1 (h a b ne).2 near

theorem first : Private 0 0 ⟨0,-7/4⟩ := by
  apply by_gaps _ _ ![![0,-2,1],![-2,0,1],![1,-2,-1]]
  intro a b ne
  obtain ⟨l,u,v,w,s,t,h⟩ := radicals
  fin_cases a <;> fin_cases b
  all_goals first | exact (ne (by decide)).elim | skip
  all_goals constructor <;> norm_num [proj,normal,layer,root,turn,Complex.mul_re,Complex.mul_im] <;>
    nlinarith only [l,u,v,w,s,t,h]

theorem second : Private 1 0 ⟨-12/5,26/5⟩ := by
  apply by_gaps _ _ ![![-3,5,-4],![4,1,-6],![-6,2,3]]
  intro a b ne
  obtain ⟨l,u,v,w,s,t,h⟩ := radicals
  fin_cases a <;> fin_cases b
  all_goals first | exact (ne (by decide)).elim | skip
  all_goals constructor <;> norm_num [proj,normal,layer,root,turn,Complex.mul_re,Complex.mul_im] <;>
    nlinarith only [l,u,v,w,s,t,h]

end Green41PrivateStripeWitnesses

#print axioms Green41PrivateStripeWitnesses.first
#print axioms Green41PrivateStripeWitnesses.second
