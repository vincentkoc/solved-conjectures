import FormalConjectures.Wikipedia.EulerSumOfPowers
import Mathlib.Tactic

/-! Removing common prime factors from the original homogeneous sum of positive powers. -/

set_option pp.fullNames true

open Finset

namespace EulerSumOfPowers.Height

theorem term_lt_base {n k b : ℕ} (hn : 1 < n) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (sum : ∑ i, (a i)^k=b^k) (i : Fin n) : a i < b := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,ne⟩ := exists_ne i
  have add : (a i)^k+(a j)^k ≤ ∑ l, (a l)^k := by
    have small := sum_le_sum_of_subset (f:=fun l => (a l)^k)
      (subset_univ ({i,j} : Finset (Fin n)))
    simpa [ne.symm] using small
  have positive := pow_pos (ha j) k
  by_contra! bad
  have := Nat.pow_le_pow_left bad k
  omega

/-- A prime-primitive solution with the same exponent and number of terms has right-hand
base at most the original one. The original bases may have arbitrary common factors. -/
theorem prime_descent (p : ℕ) (hp : p.Prime) (n k : ℕ) (hk : 0 < k) (b : ℕ)
    (hb : 0 < b) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) (sum : ∑ i, (a i)^k=b^k) :
    ∃ c : Fin n → ℕ, ∃ t : ℕ, 0<t ∧ t≤b ∧ (∀ i, 0<c i) ∧
      (∑ i, (c i)^k=t^k) ∧ ∃ i, ¬ p ∣ c i := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases prim : ∃ i, ¬p ∣ a i
    · exact ⟨a,b,hb,le_rfl,ha,sum,prim⟩
    push Not at prim
    choose f hf using prim
    have S : p^k*(∑ i, (f i)^k)=b^k := by
      simp_rw [hf,mul_pow] at sum
      simpa only [mul_sum] using sum
    have div : p ∣ b := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p hk.ne') ⟨_,S.symm⟩)
    obtain ⟨t,bt⟩ := div
    have ht : 0 < t := by by_contra! bad; simp [bt,Nat.eq_zero_of_le_zero bad] at hb
    have lt : t < b := by rw [bt]; nlinarith [hp.two_le]
    have fpos (i) : 0 < f i := by have := ha i; rw [hf] at this; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at this
    have red : (∑ i, (f i)^k)=t^k := by
      rw [bt,mul_pow] at S
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) S
    obtain ⟨c,v,hv,le,hc,e,noprime⟩ := ih t lt ht f fpos red
    exact ⟨c,v,hv,le.trans lt.le,hc,e,noprime⟩

/-- If the count of summands prime to p is one, then its kth power is
congruent to the entire sum modulo p^k. -/
theorem isolated_term {p n k b : ℕ} (a : Fin n → ℕ)
    (sum : ∑ i, (a i)^k=b^k) (one : (univ.filter (fun i => ¬p ∣ a i)).card=1) :
    ∃ i, ¬p ∣ a i ∧ p^k ∣ b^k-(a i)^k := by
  classical
  obtain ⟨i,eqn⟩ := card_eq_one.mp one
  have mem (j : Fin n) : ¬p ∣ a j ↔ j=i := by
    simpa using (show j∈univ.filter (fun t => ¬p ∣ a t) ↔ j∈({i} : Finset (Fin n)) by rw [eqn])
  refine ⟨i,(mem i).mpr rfl,?_⟩
  have d : p^k ∣ ∑ j ∈ univ.erase i, (a j)^k := by
    apply Finset.dvd_sum
    intro j hj
    have other := (mem_erase.mp hj).1
    have factor : p ∣ a j := by by_contra h; exact other ((mem j).mp h)
    exact pow_dvd_pow_of_dvd factor _
  have decomp := sum_erase_add (univ : Finset (Fin n)) (fun j => (a j)^k) (mem_univ i)
  rw [sum] at decomp
  rwa [← decomp,Nat.add_sub_cancel]

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.term_lt_base
#print axioms EulerSumOfPowers.Height.prime_descent
