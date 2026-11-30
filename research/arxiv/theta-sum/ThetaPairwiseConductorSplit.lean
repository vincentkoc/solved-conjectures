import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Tactic

/-! Every sufficiently small conductor covered by the lcm is a product of two coprime bounded moduli. -/
open Finset
namespace Arxiv.«2501.03234».ThetaPairwiseConductorSplit

lemma crossing {ι : Type*} [DecidableEq ι] (L : ℕ) (hL : 0<L) (f : ι → ℕ)
    (s : Finset ι) (small : ∀ i∈s,f i≤L) (large : L≤∏ i∈s,f i) :
    ∃ t⊆s,L≤∏ i∈t,f i ∧ (∏ i∈t,f i)≤L*L := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,large,by simp only [prod_empty]; have positive := Nat.mul_pos hL hL; omega⟩
  | @insert i s hi ih =>
    by_cases enough : L≤∏ j∈s,f j
    · obtain ⟨t,sub,lo,up⟩ := ih (fun j m => small j (mem_insert_of_mem m)) enough
      exact ⟨t,sub.trans (subset_insert _ _),lo,up⟩
    · refine ⟨insert i s,Subset.rfl,large,?_⟩
      rw [prod_insert hi]
      exact Nat.mul_le_mul (small i (mem_insert_self _ _)) (by omega)

theorem split {q H : ℕ} (hH : 0<H) (dvd : q∣Nat.lcmUpto H) (bound : q≤H*H.sqrt) :
    ∃ a∈Icc 1 H,∃ b∈Icc 1 H,a.Coprime b ∧ a*b=q := by
  have qpos := Nat.pos_of_dvd_of_pos dvd (Nat.lcmUpto_pos H)
  by_cases short : q≤H
  · exact ⟨q,mem_Icc.mpr ⟨qpos,short⟩,1,mem_Icc.mpr ⟨le_rfl,hH⟩,by simp,by simp⟩
  let L := H.sqrt
  let f (p : ℕ) := p^q.factorization p
  have lpos : 0<L := Nat.sqrt_pos.mpr hH
  have boundL : L*L≤H := Nat.sqrt_le H
  have lH : L≤H := Nat.sqrt_le_self H
  have all : (∏ p∈q.primeFactors,f p)=q := (Nat.prod_primeFactors_pow_factorization qpos.ne').symm
  have fH (p : ℕ) (m : p∈q.primeFactors) : f p≤H := by
    have pp := Nat.prime_of_mem_primeFactors m
    have le := (Nat.factorization_prime_le_iff_dvd qpos.ne' (Nat.lcmUpto_ne_zero H)).mpr dvd p pp
    rw [Nat.factorization_lcmUpto H pp] at le
    exact (Nat.pow_le_pow_right pp.pos le).trans (Nat.pow_log_le_self p hH.ne')
  have subset : ∃ t⊆q.primeFactors,L≤∏ i∈t,f i ∧ (∏ i∈t,f i)≤H := by
    by_cases big : ∃ p∈q.primeFactors,L≤f p
    · obtain ⟨p,hp,up⟩ := big
      exact ⟨{p},singleton_subset_iff.mpr hp,by simpa using up,by simpa using fH p hp⟩
    · push Not at big
      obtain ⟨t,sub,lo,hi⟩ := crossing L lpos f q.primeFactors (fun p m => (big p m).le) (by rw [all];omega)
      exact ⟨t,sub,lo,hi.trans boundL⟩
  obtain ⟨t,sub,lo,hi⟩ := subset
  let a := ∏ i∈t,f i
  let b := ∏ i∈q.primeFactors\t,f i
  have eq : a*b=q := by rw [Nat.mul_comm];exact (prod_sdiff sub).trans all
  have blew : b≤H := by
    by_contra! bad
    have contra := (Nat.mul_lt_mul_of_pos_right bad lpos).trans_le (Nat.mul_le_mul_left b lo)
    rw [Nat.mul_comm b a,eq] at contra
    exact (Nat.not_lt_of_ge bound) contra
  refine ⟨a,mem_Icc.mpr ⟨lpos.trans_le lo,hi⟩,b,mem_Icc.mpr ⟨?_,blew⟩,?_,eq⟩
  · by_contra! z
    have zero : b=0 := by omega
    rw [zero,Nat.mul_zero] at eq;omega
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (sub hp))
      (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1) (fun same => (mem_sdiff.mp hr).2 (same ▸ hp))

end Arxiv.«2501.03234».ThetaPairwiseConductorSplit
#print axioms Arxiv.«2501.03234».ThetaPairwiseConductorSplit.split
