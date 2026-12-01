import Erdos478DividedDifferencePrimeMass

/-! Simultaneous removal of the exceptional nodes for a finite set of
primes bounds the product of the remaining smooth polynomial values. -/
namespace Erdos478.TrimmedSchur
open Finset Polynomial

theorem trim_set (Q : Finset ℕ) (primes : ∀ q∈Q,q.Prime) (M N d : ℕ) (g : ℤ[X])
    (mon : g.Monic) (deg : g.natDegree=d) :
    ∃ R⊆range N,N≤R.card+Q.card*d ∧ ∀ q∈Q,
      (∑ i∈R,ord q (value g M i))≤d*(2*N.factorial.factorization q) := by
  classical
  have pick (q : ℕ) : ∃ T : Finset ℕ,T.card≤d ∧ (q∈Q → ∀ R⊆range N,Disjoint R T →
      (∑ i∈R,ord q (value g M i))≤d*(2*N.factorial.factorization q)) := by
    by_cases hq : q∈Q
    · obtain ⟨T,_,hc,bound⟩ := trim_prime (primes q hq) M N d g mon deg (range N) Subset.rfl
      exact ⟨T,hc,fun _ R sub dis ↦ (bound R sub dis).2⟩
    · exact ⟨∅,by simp,fun h ↦ (hq h).elim⟩
  choose T sizes bound using pick
  let U := Q.biUnion T
  let R := range N \ U
  have hu : U.card≤Q.card*d := card_biUnion_le_card_mul Q T d (fun q _ ↦ sizes q)
  have c := card_le_card_sdiff_add_card (s:=range N) (t:=U)
  rw [card_range] at c
  refine ⟨R,sdiff_subset,c.trans (Nat.add_le_add_left hu _),?_⟩
  intro q hq
  exact bound q hq R sdiff_subset (disjoint_left.mpr (fun i hi hT ↦
    (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨q,hq,hT⟩)))

theorem smooth_product (Q R : Finset ℕ) (d N : ℕ) (f : ℕ → ℤ) (nz : ∀ i∈R,f i≠0)
    (smooth : ∀ i∈R,(f i).natAbs.primeFactors⊆Q)
    (bound : ∀ q∈Q,(∑ i∈R,ord q (f i))≤d*(2*N.factorial.factorization q)) :
    (∏ i∈R,(f i).natAbs) ∣ N.factorial^(2*d) := by
  classical
  have nf := fun i hi ↦ Int.natAbs_ne_zero.mpr (nz i hi)
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr nf) (pow_ne_zero _ N.factorial_ne_zero)).mp
  intro q
  rw [Nat.factorization_prod nf,Nat.factorization_pow]
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases hq : q∈Q
  · exact (bound q hq).trans_eq (by ring)
  · have none (i : ℕ) (hi : i∈R) : (f i).natAbs.factorization q=0 := by
      by_contra ne
      exact hq (smooth i hi (Finsupp.mem_support_iff.mpr ne))
    rw [sum_eq_zero none]
    exact Nat.zero_le _

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.trim_set
#print axioms Erdos478.TrimmedSchur.smooth_product
