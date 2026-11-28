import Erdos478SpacingCertificate
import Mathlib.NumberTheory.Chebyshev

/-! # Prime weights for overlapping short factorial collisions -/
namespace Erdos478.PrimeSpacing
open Finset Real
open scoped Classical
noncomputable section

theorem cluster_mono {p K k S s : ℕ} (hk : k≤K) (hs : s≤S) (h : Cluster p k s) : Cluster p K S := by
  obtain ⟨i,j,a,b,ai,bj,ak,bk,ij,span,ne⟩ := h
  exact ⟨i,j,a,b,ai,bj,ak.trans hk,bk.trans hk,ij,span.trans hs,ne⟩

def budget (K S : ℕ) : ℝ := ((S:ℝ)+1)*K^4*log ((S:ℝ)+K+2)

/-- Sum the logarithms of distinct prime divisors of a positive integer. -/
theorem divisor_weights (B : Finset ℕ) {N : ℕ} (pos : 0<N)
    (h : ∀ p∈B, p.Prime ∧ p∣N) : ∑ p∈B,log p≤log N := by
  have sub : B⊆N.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(h p hp).1,(h p hp).2,pos.ne'⟩
  have div : (∏ p∈B,p)∣N := (Finset.prod_dvd_prod_of_subset B N.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd N)
  have realBound : (∏ p∈B,(p:ℝ))≤N := by
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd pos div
  have pr (p : ℕ) (hp : p∈B) : 0<(p:ℝ) := Nat.cast_pos.mpr (h p hp).1.pos
  simpa only [Real.log_prod (fun p hp => (pr p hp).ne')] using Real.log_le_log (Finset.prod_pos pr) realBound

/-- Count each exceptional prime only once, regardless of the number of witnesses. -/
theorem weighted_budget (B : Finset ℕ) {K S : ℕ}
    (exceptional : ∀ p∈B, p.Prime ∧ Cluster p K S) : ∑ p∈B, log p ≤ budget K S := by
  apply (divisor_weights B (certificate_pos K S) (fun p hp =>
    ⟨(exceptional p hp).1,cluster_dvd (exceptional p hp).1 (exceptional p hp).2⟩)).trans
  have h : (certificate K S:ℝ)≤((S+K+2 : ℕ):ℝ)^((S+1)*K^4) := by exact_mod_cast certificate_bound K S
  simpa only [budget,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
    Real.log_le_log (Nat.cast_pos.mpr (certificate_pos K S)) h

def exceptional (X : ℕ) (K S : ℕ → ℕ) :=
  (Nat.primesLE X).filter fun p => Cluster p (K p) (S p)

theorem moving_budget (X : ℕ) {K S : ℕ → ℕ} (hk : Monotone K) (hs : Monotone S) :
    ∑ p∈exceptional X K S, log p ≤ budget (K X) (S X) := by
  apply weighted_budget
  intro p hp
  obtain ⟨pm,cluster⟩ := mem_filter.mp hp
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pm
  exact ⟨pr,cluster_mono (hk le) (hs le) cluster⟩

/-- A uniform finite bound for the exceptional primes above any real threshold. -/
theorem high_prime_bound (X : ℕ) {K S : ℕ → ℕ} (hk : Monotone K) (hs : Monotone S) {Y : ℝ} (pos : 0<Y) :
    (((exceptional X K S).filter fun p : ℕ => Y≤(p:ℝ)).card : ℝ)*log Y ≤ budget (K X) (S X) := by
  let B := (exceptional X K S).filter fun p : ℕ => Y≤(p:ℝ)
  have data (p : ℕ) (h : p∈B) : p.Prime ∧ Cluster p (K X) (S X) := by
    obtain ⟨pm,c⟩ := mem_filter.mp (mem_filter.mp h).1
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pm
    exact ⟨pr,cluster_mono (hk le) (hs le) c⟩
  have lower := sum_le_sum (fun p (h : p∈B) => Real.log_le_log pos (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul] at lower
  exact lower.trans (weighted_budget B data)

#print axioms cluster_mono
#print axioms budget
#print axioms divisor_weights
#print axioms weighted_budget
#print axioms exceptional
#print axioms moving_budget
#print axioms high_prime_bound
end
end Erdos478.PrimeSpacing
