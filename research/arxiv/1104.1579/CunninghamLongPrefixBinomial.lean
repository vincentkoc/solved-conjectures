import CunninghamFixedOrderAmplifier
import CunninghamGrowingLength
import CunninghamSquarefreeWaitingTime

/-! A uniform finite sieve bound for the canonical integer Cunningham prefixes. -/

namespace CunninghamChain.CyclicSieve

open Finset Filter Real

/-- The incomplete-interval loss for small seeds is independent of the number of sieve products. -/
theorem prefix_binomial_bound (b : Bool) (k r Z N : ℕ) (Q : Finset ℕ)
    (local_primes : ∀ q ∈ Q, q.Prime ∧ 2<q ∧ k<orderOf (2:ZMod q) ∧ q≤Z) :
    ((primePrefixSeedCount b k N - (Z+1):ℕ):ℝ) *
      (Q.card.choose r * ((k:ℝ)/Z)^r) ≤
        2*((N+1:ℕ)+2*((Z^r)^2:ℕ)*harmonic ((Z^r)^2) : ℝ) := by
  classical
  let q (i : Q) := i.val
  let (i : Q) : NeZero (q i) := ⟨(local_primes i.val i.property).1.ne_zero⟩
  have distinct : Pairwise (fun i j : Q => (q i).Coprime (q j)) := fun i j h =>
    (Nat.coprime_primes (local_primes i i.property).1 (local_primes j j.property).1).mpr
      (fun eq => h (Subtype.ext eq))
  have ex (i : Q) := prime_prefix_exclusions b k (q i) (local_primes i i.property).1
    (local_primes i i.property).2.1 (local_primes i i.property).2.2.1.le
  choose R hc ha using ex
  let P := (range (N+1)).filter (fun p => ∀ i < k, ((if b then firstKindTerm else secondKindTerm) p i).Prime)
  let A := P.filter (Z<·)
  have pcard : P.card=primePrefixSeedCount b k N := by simp [P,primePrefixSeedCount]
  have lower : primePrefixSeedCount b k N - (Z+1) ≤ A.card := by
    have sub : (P.filter fun n => ¬Z<n) ⊆ range (Z+1) := fun n hn =>
      mem_range.mpr (by have := (mem_filter.mp hn).2; omega)
    have low := card_le_card sub
    have split := card_filter_add_card_filter_not (s:=P) (Z<·)
    dsimp only [A]
    rw [← pcard]; simp only [card_range] at low; omega
  have regular (i : Q) : (R i).card=k ∧ k<q i ∧ q i≤Z := by
    refine ⟨hc i,?_,(local_primes i i.property).2.2.2⟩
    obtain ⟨T,ht,_⟩ := prime_prefix_exclusions b (k+1) (q i) (local_primes i i.property).1
      (local_primes i i.property).2.1 (local_primes i i.property).2.2.1
    have h := T.card_le_univ
    have hh : k+1≤q i := by simpa only [ht,ZMod.card] using h
    omega
  have bound := fixed_order_sieve q distinct R k Z r (N+1) regular A
    ((filter_subset ..).trans (filter_subset ..))
    (fun n hn i => ha i n ((local_primes i i.property).2.2.2.trans_lt (mem_filter.mp hn).2)
      (mem_filter.mp (mem_filter.mp hn).1).2)
  simp only [Fintype.card_coe] at bound
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lower) (by positivity)).trans bound

/-- Finite lower bound for a binomial coefficient when there are twice as many
candidate moduli as selected factors. -/
theorem binomial_mass {r L : ℕ} (rp : 0<r) (enough : 2*r≤L) :
    ((L:ℝ)/(2*r))^r ≤ (L.choose r:ℝ) := by
  have small : (L:ℝ)/2 ≤ ((L+1-r:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : r≤L+1)]
    push_cast; linarith [show 2*(r:ℝ)≤L by exact_mod_cast enough]
  have fac : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  apply le_trans _ (Nat.pow_le_choose (α:=ℝ) r L)
  rw [le_div_iff₀ (by exact_mod_cast r.factorial_pos : (0:ℝ)<r.factorial)]
  calc
    _ ≤ ((L:ℝ)/(2*r))^r * (r:ℝ)^r :=
      mul_le_mul_of_nonneg_left fac (by positivity)
    _ = ((L:ℝ)/2)^r := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) small r

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.prefix_binomial_bound
#print axioms CunninghamChain.CyclicSieve.binomial_mass
