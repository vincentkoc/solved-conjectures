import HosoyaUpperFactorCensus

/-! A closed Möbius formula for each distinct irreducible-factor count at ordinary primes. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial
open scoped Polynomial
noncomputable section

theorem mobius_factor_count {p : ℕ} [Fact p.Prime] (hp5 : p≠5) (hp11 : p≠11)
    (r : ℕ) {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    (degreeCount ((upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))) n : ℤ) =
      (∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 *
        (predictedRoots p r d x.2 : ℤ))/(n:ℤ) := by
  let F := (upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))
  let f : ℕ → ℤ := fun j => (j:ℤ)*(degreeCount F j : ℤ)
  let g : ℕ → ℤ := fun j => predictedRoots p r d j
  have mass : ∀ j>0, ∑ k ∈ j.divisors, f k=g j := by
    intro j hj
    dsimp only [f,g]
    exact_mod_cast upper_degree_count_sum hp5 hp11 r hd hj
  have inv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp mass n hn
  change (degreeCount F n : ℤ)=(∑ x ∈ n.divisorsAntidiagonal,ArithmeticFunction.moebius x.1*g x.2)/(n:ℤ)
  simp only [Int.cast_id] at inv
  rw [inv]
  exact (Int.mul_ediv_cancel_left _ (by exact_mod_cast hn.ne' : (n:ℤ)≠0)).symm

#print axioms mobius_factor_count
end
end Arxiv.«2211.10788».IndexFactorCensus
