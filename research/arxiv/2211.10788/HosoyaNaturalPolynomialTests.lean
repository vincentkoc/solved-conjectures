import HosoyaBilateralPrimeFibres
import HosoyaFiveQuinticTests
import Mathlib.Analysis.Polynomial.Order

/-! At index 2 modulo 6 the signed fibre above 5 is exactly zero.
Positive leading coefficient makes the cofinal tests agree with the
canonical natural-index sequence. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial CongruenceClosure AlmostPrimeClosure PrimeFibre Finset Filter
noncomputable section

def naturalValue (P : ℤ[X]) (x : ℤ) : ℕ :=
  lucasFibonacciSum (2+6*P.eval x).toNat

def naturalTests (P : ℤ[X]) (E : ℕ) : Prop := ∀ m : ℕ, 0 < m → m.Coprime E →
  ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧ naturalValue P p ≡ 5 [MOD m]

theorem naturalValue_five (P : ℤ[X]) (x : ℤ) : naturalValue P x=5 ↔ P.eval x=0 := by
  constructor
  · intro hit
    by_cases good : 0 ≤ 2+6*P.eval x
    · have eq := congrArg (fun v : ℕ => (v:ℤ)) hit
      change ((lucasFibonacciSum (2+6*P.eval x).toNat:ℕ):ℤ)=5 at eq
      rw [←signed_nat,Int.toNat_of_nonneg good] at eq
      rcases QuinticIndex.five_fibre _ eq with a|a <;> omega
    · simp [naturalValue,Int.toNat_of_nonpos (by omega : 2+6*P.eval x ≤ 0),lucasFibonacciSum] at hit
  · intro eq
    simpa [naturalValue,eq] using lucas_fibonacci_sum_two

theorem five_prime_tests (P : ℤ[X]) {E : ℕ} (he : 0<E) :
    primeTests P 2 6 E 5 ↔ PrimeIntersective P := by
  rw [prime_tests_iff_fibre P 2 (by decide : 0<6) he 5]
  have eq : signedFibres 2 6 5={0} := by decide +kernel
  simp [eq]

private theorem eventually_eval_nonneg (P : ℤ[X]) (lc : 0<P.leadingCoeff) :
    ∀ᶠ p : ℕ in atTop, 0 ≤ P.eval (p:ℤ) := by
  by_cases zero : P.natDegree=0
  · have h := eq_C_of_natDegree_eq_zero zero
    rw [h,leadingCoeff_C] at lc
    exact Eventually.of_forall fun _ => by rw [h,eval_C];exact lc.le
  let Q := P.map (Int.castRingHom ℝ)
  have inj := Int.cast_injective (α:=ℝ)
  have deg : 0<Q.degree := natDegree_pos_iff_degree_pos.mp (by
    rw [show Q.natDegree=P.natDegree from natDegree_map_eq_of_injective inj _];omega)
  have lead : 0 ≤ Q.leadingCoeff := by
    rw [show Q.leadingCoeff=(P.leadingCoeff:ℝ) from leadingCoeff_map_of_injective inj _]
    exact_mod_cast lc.le
  have lim := (Q.tendsto_atTop_of_leadingCoeff_nonneg deg lead).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually_ge_atTop 0] with p hp
  change 0 ≤ Q.eval (p:ℝ) at hp
  have eq : Q.eval (p:ℝ)=((P.eval (p:ℤ):ℤ):ℝ) := by
    simpa only [Q,eval_map,Int.cast_natCast,Int.coe_castRingHom] using
      (P.eval₂_at_apply (Int.castRingHom ℝ) (p:ℤ))
  rw [eq] at hp
  exact_mod_cast hp

theorem natural_tests_iff (P : ℤ[X]) (lc : 0<P.leadingCoeff) {E : ℕ} (he : 0<E) :
    naturalTests P E ↔ PrimeIntersective P := by
  rw [←five_prime_tests P he]
  obtain ⟨N,cut⟩ := eventually_atTop.mp (eventually_eval_nonneg P lc)
  have same (p : ℕ) (high : N ≤ p) : (naturalValue P p:ℤ)=signed (2+6*P.eval (p:ℤ)) := by
    have good : 0 ≤ 2+6*P.eval (p:ℤ) := by have := cut p high;omega
    rw [naturalValue,←signed_nat,Int.toNat_of_nonneg good]
  constructor
  · intro h m hm cp B
    obtain ⟨p,g,pr,hit⟩ := h m hm cp (max B N)
    have big : N ≤ p := by omega
    refine ⟨p,by omega,pr,?_⟩
    simpa only [Nat.cast_ofNat,same p big] using Int.natCast_modEq_iff.mpr hit
  · intro h m hm cp B
    obtain ⟨p,g,pr,hit⟩ := h m hm cp (max B N)
    refine ⟨p,by omega,pr,Int.natCast_modEq_iff.mp ?_⟩
    simpa only [Nat.cast_ofNat,same p (by omega : N ≤ p)] using hit

#print axioms naturalValue_five
#print axioms natural_tests_iff
end
end Arxiv.«2211.10788».LeadingCoefficient
