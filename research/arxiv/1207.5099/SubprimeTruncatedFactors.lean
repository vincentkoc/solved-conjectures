import CarmichaelTotientPrimeFactorVariance
import SternMertensProduct
import SubprimeRepeatedFactors

/-! # Distinct prime divisors through the square root, with their sharp mean coefficient -/

namespace Arxiv.«1207.5099».RayFixedPoints
open Finset Real CarmichaelTotient.LocalMultiplicities

def smallPrimes (X : ℕ) := (X.sqrt+1).primesBelow

theorem distinct_bound {n X : ℕ} (hn : 0<n) (le : n≤X) :
    n.primeFactors.card ≤ (hits (smallPrimes X) n).card+1 := by
  let S := hits (smallPrimes X) n
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow mem,dv,hn.ne'⟩
  have big {p : ℕ} (hp : p∈n.primeFactors \ S) : X.sqrt+1≤p := by
    obtain ⟨f,ns⟩ := mem_sdiff.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp f
    by_contra! small
    exact ns (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨small,pr⟩,dv⟩)
  have unique : (n.primeFactors \ S).card≤1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra ne
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
    obtain ⟨qr,qd,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hq).1
    have bound := Nat.le_of_dvd hn (((Nat.coprime_primes pr qr).mpr ne).mul_dvd_of_dvd_of_dvd pd qd)
    have low := Nat.mul_le_mul (big hp) (big hq)
    exact (Nat.lt_succ_sqrt X).not_ge (low.trans (bound.trans le))
  have count := card_sdiff_add_card_eq_card sub
  change n.primeFactors.card ≤ S.card+1
  omega

theorem small_card (X : ℕ) : (smallPrimes X).card ≤ X.sqrt := by
  have h : smallPrimes X ⊆ Icc 1 X.sqrt := by
    intro p hp
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hp
    exact mem_Icc.mpr ⟨pr.one_le,by omega⟩
  simpa using card_le_card h

theorem reciprocal_mass {k : ℕ} (hk : 2≤k) :
    mass k.primesBelow ≤ 4+log (1+log k) := by
  let f (p : ℕ) := 1-(p:ℝ)⁻¹
  have pos (p : ℕ) (hp : p∈k.primesBelow) : 0<f p := by
    have lt : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ lt)
  have each (p : ℕ) (hp : p∈k.primesBelow) : (p:ℝ)⁻¹ ≤ -log (f p) := by
    have h := log_le_sub_one_of_pos (pos p hp)
    dsimp [f] at *
    linarith
  have lb := SternPrime.QuadraticSieve.prime_product_lower hk
  have den : 0<1+log (k:ℝ) := by have := log_natCast_nonneg k; linarith
  have loglb := log_le_log (div_pos (exp_pos _) den) lb
  rw [log_div (exp_pos _).ne' den.ne',log_exp] at loglb
  have logprod : log (∏ p ∈ k.primesBelow, f p) = ∑ p ∈ k.primesBelow, log (f p) :=
    Real.log_prod (fun p hp ↦ (pos p hp).ne')
  change _ ≤ log (∏ p ∈ k.primesBelow, f p) at loglb
  rw [logprod] at loglb
  have h := sum_le_sum each
  rw [Finset.sum_neg_distrib] at h
  change (∑ p ∈ k.primesBelow, (p:ℝ)⁻¹) ≤ _
  linarith

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.distinct_bound
#print axioms Arxiv.«1207.5099».RayFixedPoints.small_card
#print axioms Arxiv.«1207.5099».RayFixedPoints.reciprocal_mass
