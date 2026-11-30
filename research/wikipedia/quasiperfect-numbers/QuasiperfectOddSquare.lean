import FormalConjectures.Wikipedia.QuasiperfectNumbers
import Mathlib.NumberTheory.SumTwoSquares

/-! # The odd square condition for quasiperfect numbers -/

open Nat Finset
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

theorem square_of_odd_of_odd_sigma (n : ℕ) : Odd n → Odd (σ 1 n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    intro ho hs
    have hop : Odd p := by
      by_contra! h
      exact (Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp h).pow_of_ne_zero hk.ne')) ho
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd] at hs
    have he : Even k := by
      simpa [hop.pow, Nat.odd_add_one] using hs
    obtain ⟨i, hi⟩ := he
    exact ⟨p^i, by rw [hi, pow_add]⟩
  | coprime a b _ _ hab ia ib =>
    intro ho hs
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    rw [Nat.odd_mul] at ho
    exact (ia ho.1 hs.1).mul (ib ho.2 hs.2)

private theorem sigma_two_power (k : ℕ) : σ 1 (2^k) + 1 = 2^(k+1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ (2:ℕ) (k+1)]
    omega

private theorem nonsquare_neg_one_of_three_mod_four (m : ℕ) (hm : m % 4 = 3) :
    ¬ IsSquare (-1 : ZMod m) := by
  intro hs
  obtain ⟨u,v,huv⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have hu := Nat.mod_lt u (by decide : 0 < 4)
  have hv := Nat.mod_lt v (by decide : 0 < 4)
  rw [huv,Nat.add_mod,Nat.pow_mod u,Nat.pow_mod v] at hm
  interval_cases (u%4) <;> interval_cases (v%4) <;> norm_num at hm

/-- Cattaneo's odd-square restriction in the pinned quasiperfect predicate. -/
theorem odd_square {n : ℕ} (hq : Quasiperfect n) : Odd n ∧ IsSquare n := by
  have hn : n ≠ 0 := by rintro rfl; simp [Quasiperfect] at hq
  have hs : Odd (σ 1 n) := by rw [hq]; exact ⟨n,rfl⟩
  let k := n.factorization 2
  let t := n / 2^k
  have hcop : Nat.Coprime 2 t := Nat.coprime_ordCompl Nat.prime_two hn
  have hsplit : 2^k * t = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hot : Odd t := Nat.coprime_two_left.mp hcop
  rw [← hsplit, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k),
    Nat.odd_mul] at hs
  obtain ⟨u,hu⟩ := square_of_odd_of_odd_sigma t hot hs.2
  suffices hk : k = 0 by
    have he : t = n := by simpa [hk] using hsplit
    exact he ▸ ⟨hot,u,hu⟩
  by_contra hk
  let m := σ 1 (2^k)
  have hm : m+1 = 2^(k+1) := sigma_two_power k
  have hm4 : m%4 = 3 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hj,pow_succ,pow_succ] at hm
    omega
  have he : m * σ 1 t = (m+1)*t + 1 := by
    unfold Quasiperfect at hq
    rw [← hsplit, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)] at hq
    simpa [hm,pow_succ,mul_assoc,mul_left_comm,mul_comm,m] using hq
  have he' := congrArg (fun a : ℕ ↦ (a : ZMod m)) he
  push_cast at he'
  simp only [ZMod.natCast_self,zero_mul,zero_add,one_mul] at he'
  apply nonsquare_neg_one_of_three_mod_four m hm4
  refine ⟨(u : ZMod m), ?_⟩
  rw [hu,Nat.cast_mul] at he'
  linear_combination he'

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.square_of_odd_of_odd_sigma
#print axioms QuasiperfectNumbers.DivisorSpacing.odd_square
