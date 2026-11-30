import PollockPrimePowerSeconds
import Mathlib.Data.Nat.Factorization.Induction

/-! A uniform lower count for every positive modulus. -/
namespace PollocksConjecture.LocalPairs

open Finset

private theorem map_scaled {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (x : R) :
    f (scaled x)=scaled (f x) := by norm_num [scaled, map_ofNat]

theorem coprime_seconds (a b : ℕ) [NeZero a] [NeZero b] (cop : a.Coprime b)
    (t : ZMod (a*b)) :
    (seconds a ((ZMod.chineseRemainder cop) t).1).card*
      (seconds b ((ZMod.chineseRemainder cop) t).2).card ≤ (seconds _ t).card := by
  classical
  let e := ZMod.chineseRemainder cop
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => e.symm z)
  · rintro ⟨y,z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    obtain ⟨v,hv⟩ := (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,e.symm (u,v),e.injective ?_⟩
    rw [map_add,map_scaled e,map_scaled e,e.apply_symm_apply,e.apply_symm_apply]
    exact Prod.ext hu hv
  · exact e.symm.injective.injOn

theorem all_moduli (n : ℕ) [NeZero n] (t : ZMod n) :
    n ≤ 5^n.primeFactors.card*(seconds n t).card := by
  classical
  revert t
  revert ‹NeZero n›
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro inst; exact (NeZero.ne 0 rfl).elim
  | prime_pow p k hp =>
    let : Fact p.Prime := ⟨hp⟩
    cases k with
    | zero =>
      simp only [pow_zero]
      intro inst t
      have full : seconds 1 t=univ := by
        simp [seconds,eq_iff_true_of_subsingleton]
        intro y
        exact ⟨0,Subsingleton.elim _ _⟩
      simp [full]
    | succ k =>
      intro inst t
      simpa [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp] using prime_power_lower p k t
  | coprime a b ha hb cop ia ib =>
    intro inst
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    intro t
    have hm := Nat.mul_le_mul (ia ((ZMod.chineseRemainder cop t).1)) (ib ((ZMod.chineseRemainder cop t).2))
    have count := coprime_seconds a b cop t
    rw [cop.primeFactors_mul,card_union_of_disjoint cop.disjoint_primeFactors,pow_add]
    apply le_trans hm
    calc
      _ = (5^a.primeFactors.card*5^b.primeFactors.card)*_ := mul_mul_mul_comm _ _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ count

#print axioms PollocksConjecture.LocalPairs.coprime_seconds
#print axioms PollocksConjecture.LocalPairs.all_moduli

end PollocksConjecture.LocalPairs
