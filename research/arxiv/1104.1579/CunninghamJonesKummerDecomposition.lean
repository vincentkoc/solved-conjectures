import CunninghamJonesOddConductor
import CunninghamJonesFactorCountFormula

/-! Prime ideals above two in a Jones number field, with inertia degrees and ramification indices. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Algebra NumberField Ideal UniqueFactorizationMonoid
open scoped NumberField Polynomial Classical
noncomputable section

theorem jones_primes_above_two {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) (a h d : ℕ) (odd : Odd d)
    (minimal : minpoly ℤ θ=jonesSumPolynomial (4*a+2) (2^h*d)) :
    ∃ E : primesOver (span {(2:ℤ)}) (𝓞 K) ≃ RingOfIntegers.monicFactorsMod θ 2,
      ∀ g : RingOfIntegers.monicFactorsMod θ 2,
        let Q : Ideal (𝓞 K) := E.symm g
        Q.inertiaDeg ℤ=g.val.natDegree ∧ Q.ramificationIdx ℤ+(if g.val=X-1 then 1 else 0)=
          (if g.val=X then 1 else 0)+2^h*(if g.val∈normalizedFactors (X^d-1:Binary) then 1 else 0) := by
  have jp : 0<2^h*d := Nat.mul_pos (by positivity) odd.pos
  have hp := jones_exponent_odd pb θ gen a jp minimal
  let E := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  refine ⟨E,fun g => ⟨NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp g.property,?_⟩⟩
  dsimp only [E]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' hp g.property]
  have nz := map_monic_ne_zero (minpoly.monic θ.isIntegral) (f:=Int.castRingHom (ZMod 2))
  have fg := (Polynomial.mem_normalizedFactors_iff nz).mp (Multiset.mem_toFinset.mp g.property)
  rw [multiplicity_eq_count_normalizedFactors fg.1 nz,fg.2.1.normalize_eq_self,minimal]
  have wt := finite_binary_weights a h d odd g.val
  rwa [finite_map_int] at wt

theorem jones_primes_above_two_count {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) (a h d : ℕ) (odd : Odd d)
    (minimal : minpoly ℤ θ=jonesSumPolynomial (4*a+2) (2^h*d)) :
    Nat.card (primesOver (span {(2:ℤ)}) (𝓞 K)) =
      (∑ v∈d.divisors, v.totient/orderOf (2:ZMod v)) + (if h=0 then 0 else 1) := by
  obtain ⟨E,_⟩ := jones_primes_above_two pb θ gen a h d odd minimal
  have jp : 0<2^h*d := Nat.mul_pos (by positivity) odd.pos
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold RingOfIntegers.monicFactorsMod
  rw [minimal,←finite_map_int PadicInt.toZMod,←count_finite_blocks jp]
  exact finite_odd_part_census a h d odd

#print axioms jones_primes_above_two
#print axioms jones_primes_above_two_count
end
end CunninghamChain.JonesFactorCounting
