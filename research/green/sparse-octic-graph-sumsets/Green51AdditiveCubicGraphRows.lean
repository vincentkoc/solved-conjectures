import Green51OddCubicPhase

/-! # Rows of a cubic graph after an arbitrary additive perturbation -/

open scoped Pointwise

open Green51FibreBalance Green51CubicOmissions

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [Algebra F K] [CharP K 2] [Fintype K]

def shear (u : K) (L : K →+ K) (z x : K) : K := u*x^3+L x+z

theorem shear_difference (u : K) (L : K →+ K) (z x h : K) :
    shear u L z x+shear u L z (x+h)=cubic u 0 0 0 x+cubic u 0 0 0 (x+h)+L h := by
  simp only [shear,cubic,map_add,zero_mul,add_zero]
  linear_combination (CharTwo.add_self_eq_zero (L x))+(CharTwo.add_self_eq_zero z)

theorem shear_hit (u : K) (L : K →+ K) (z h v : K) (nu : u≠0) (nh : h≠0)
    (odd : Algebra.trace F K 1=1) :
    (∃ x,shear u L z x+shear u L z (x+h)=v) ↔
      Algebra.trace F K ((v+L h)/(u*h^3))=1 := by
  have flip (s : K) : s+L h=v ↔ s=v+L h := by
    constructor <;> intro eq
    · rw [←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · rw [eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp_rw [shear_difference,flip]
  rw [trace_hit_iff u 0 0 0 h (v+L h) nu nh odd]
  simp only [zero_mul,add_zero,div_div,mul_comm u]

theorem degenerate_row (L : K →+ K) (z h x : K) :
    shear 0 L z x+shear 0 L z (x+h)=L h := by
  simp [shear_difference,cubic]

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.shear_difference
#print axioms Green51TwistedGraphs.shear_hit
#print axioms Green51TwistedGraphs.degenerate_row
