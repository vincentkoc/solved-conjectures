import CunninghamJonesGlobalDyadicIndex
import CunninghamJonesPrimitiveOrderConductor
import CunninghamJonesSaturatedConductor

/-! A Jones primitive integer has odd conductor exponent over the rational integers. -/
namespace CunninghamChain.JonesFactorCounting
open Algebra Polynomial NumberField
open scoped NumberField Polynomial
noncomputable section

theorem integer_order_membership {K : Type*} [Field K] [NumberField K] (θ x : 𝓞 K) :
    x∈Algebra.adjoin ℤ {θ} ↔ (x:K)∈Algebra.adjoin ℤ {(θ:K)} := by
  rw [adjoin_singleton_eq_range_aeval,adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨W,hW⟩
    refine ⟨W,?_⟩
    change aeval (algebraMap (𝓞 K) K θ) W=(x:K)
    rw [aeval_algebraMap_apply]
    exact congrArg (algebraMap (𝓞 K) K) hW
  · rintro ⟨W,hW⟩
    refine ⟨W,Subtype.ext ?_⟩
    change algebraMap (𝓞 K) K (aeval θ W)=(x:K)
    rw [←aeval_algebraMap_apply]
    exact hW

theorem jones_exponent_odd {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) (a : ℕ) {j : ℕ} (jp : 0<j)
    (minimal : minpoly ℤ θ=jonesSumPolynomial (4*a+2) j) :
    ¬2∣RingOfIntegers.exponent θ := by
  have mp : minpoly ℚ pb.gen=(jonesSumPolynomial (4*a+2) j).map (Int.castRingHom ℚ) := by
    rw [gen,←minimal]
    exact minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral
  apply exponent_odd_of_two_saturation (primitive_conductor_contains_integer pb θ gen)
  intro x hx
  apply (integer_order_membership θ x).mpr
  have cast := (integer_order_membership θ (2*x)).mp hx
  change (2:K)*(x:K)∈Algebra.adjoin ℤ {(θ:K)} at cast
  rw [←gen] at cast ⊢
  exact global_power_order_two_saturated pb a jp mp x.property cast

theorem odd_parameter_exponent {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) {t j : ℕ} (ht : Odd t) (jp : 0<j)
    (minimal : minpoly ℤ θ=jonesSumPolynomial (jonesConstant t) j) :
    ¬2∣RingOfIntegers.exponent θ := by
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four ht
  exact jones_exponent_odd pb θ gen a jp (ha ▸ minimal)

#print axioms jones_exponent_odd
#print axioms odd_parameter_exponent
end
end CunninghamChain.JonesFactorCounting
