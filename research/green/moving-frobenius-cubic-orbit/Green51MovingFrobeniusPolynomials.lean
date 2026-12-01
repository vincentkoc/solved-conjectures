import Green51CubicGraphPatternLaw
import Green51FrobeniusCubicGCD
import Green51CubeMonomialPolarization

/-! # field-dependent additive monomials and the original cubic graphs -/

open scoped Pointwise

open Green51FibreBalance Green51ReducedTrace Green51CubicRelationRanks Green51TwistedGraphs

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K]

noncomputable def linearPower (e : ℕ) : K →ₗ[F] K :=
  { toFun := powerMap K e
    map_add' := (powerMap K e).map_add
    map_smul' := fun c x => by rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) c with rfl|rfl <;> simp }

noncomputable def shears (b : I → K) (e : ℕ) : K →ₗ[F] (I → K) :=
  LinearMap.pi (fun i => (LinearMap.mulLeft F (b i)).comp (linearPower e))

theorem linear_value (b : I → K) (e : ℕ) (h : K) (i : I) : shears b e h i=b i*h^(2^e) := by
  simp [shears,linearPower,powerMap,iterateFrobenius_def]

def polynomial (u b z : K) (e : ℕ) (x : K) : K := u*x^3+b*x^(2^e)+z

theorem polynomial_eq [Fintype K] [Fintype I] (u b z : I → K) (e : ℕ) (i : I) :
    shear (u i) (coord (shears b e) i) (z i)=polynomial (u i) (b i) (z i) e := by
  funext x
  change u i*x^3+shears b e x i+z i=_
  rw [linear_value];rfl

theorem periodic [Fintype K] (m e : ℕ) (card : Fintype.card K=2^m) (u b z : K) :
    polynomial u b z (e+m)=polynomial u b z e := by
  funext x
  unfold polynomial
  rw [pow_add,mul_comm (2^e) (2^m),pow_mul,←card,FiniteField.pow_card]

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.linear_value
#print axioms Green51FrobeniusCubicOrbit.polynomial_eq
#print axioms Green51FrobeniusCubicOrbit.periodic
