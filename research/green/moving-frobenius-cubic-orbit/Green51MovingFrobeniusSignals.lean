import Green51MovingFrobeniusPolynomials
import Green51FrobeniusPowerScale
import Green51UniformDilationCoordinates

/-! # the signal on every displacement row for a common Frobenius exponent -/

open scoped Pointwise

open Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs Green51QuarticGraphs Green51CompressedCubicRows

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem power_ratio (e : ℕ) (h : K) : h^(2^(e+2))*h⁻¹^3=h^(degree e) := by
  by_cases nz : h=0
  · simp [nz,zero_pow (degree_pos e).ne']
  · have eq : 2^(e+2)=degree e+3 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ e+2 by omega)
      unfold degree;omega
    rw [eq,pow_add,mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ nz),mul_one]

theorem signal_eq (u b : I → K) (e : ℕ) :
    signal ((forms u).comp (shears b (e+2))) (rightMap u 0 0)=
      joint (·^(degree e)) (reciprocalMap u b) (rightMap u 0 0) := by
  ext p i
  change Algebra.trace F K (((shears b (e+2) p.1 i)/u i)*p.1⁻¹^3)+_ =
    Algebra.trace F K ((b i/u i)*p.1^(degree e))+_
  rw [linear_value,←power_ratio e p.1]
  congr 2
  ring

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.power_ratio
#print axioms Green51FrobeniusCubicOrbit.signal_eq
