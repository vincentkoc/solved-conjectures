import Erdos478CertifiedSignSpan
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-! A separating set of modular power characters tests rational square classes. -/

namespace Erdos478.DiscriminantCharacters
open Finset

theorem modulus_conditions (i : Fin 14) :
    2 < modulusAt i ∧ 2*((modulusAt i-1)/2) = modulusAt i-1 := by
  revert i
  decide +kernel

theorem residue_character (i j : Fin 14) :
    (residues i j : ZMod (modulusAt i))^((modulusAt i-1)/2) =
      (-1)^(characterBit i j) := by
  let p := modulusAt i
  have hh := power_table i j
  have h₂ := (modulus_conditions i).1
  have hr := congrArg (fun a : ℕ ↦ (a : ZMod p)) hh.1
  change ((residues i j ^ ((p-1)/2) % p : ℕ) : ZMod p) =
    ((if characterBit i j = 0 then 1 else p-1 : ℕ) : ZMod p) at hr
  rw [←CharP.cast_eq_mod (ZMod p) p, Nat.cast_pow] at hr
  by_cases h : characterBit i j = 0
  · simpa only [h,if_true,Nat.cast_one,pow_zero] using hr
  · have h₁ : characterBit i j = 1 := by have := hh.2.1; omega
    rw [if_neg h,Nat.cast_sub (show 1 ≤ p by exact h₂.le.trans' (by decide)),
      ZMod.natCast_self,Nat.cast_one,zero_sub] at hr
    simpa only [h₁,pow_one] using hr

/-- Any nonempty product of integers with these fourteen residue vectors has
nonsquare image in the rationals, including a product with negative factors. -/
theorem empty_of_product_square (D : Fin 14 → ℤ)
    (modular : ∀ i j, (D j : ZMod (modulusAt i)) = (residues i j : ZMod (modulusAt i)))
    (S : Finset (Fin 14)) (hs : IsSquare (∏ j ∈ S, (D j : ℚ))) : S = ∅ := by
  obtain ⟨y,hy⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare ((∏ j ∈ S, D j : ℤ) : ℚ) by
    simpa only [Int.cast_prod] using hs)
  apply separate_subset
  intro i
  let p := modulusAt i
  let : Fact p.Prime := ⟨prime_moduli i⟩
  let : Fact (2 < p) := ⟨(modulus_conditions i).1⟩
  have hprod : (∏ j ∈ S, (D j : ZMod p)) = (y : ZMod p)^2 := by
    rw [←Int.cast_prod,hy,Int.cast_mul,pow_two]
  have hn (j : Fin 14) : (D j : ZMod p) ≠ 0 := by
    rw [modular i j]
    intro hh
    exact Nat.not_dvd_of_pos_of_lt (power_table i j).2.2.1 (power_table i j).2.2.2
      ((ZMod.natCast_eq_zero_iff (residues i j) (modulusAt i)).mp hh)
  have hyn : (y : ZMod p) ≠ 0 := by
    intro h
    have hh := prod_ne_zero_iff.mpr (fun j (_ : j ∈ S) ↦ hn j)
    exact hh (by simpa only [h,zero_pow (by decide : 2 ≠ 0)] using hprod)
  have hp : (∏ j ∈ S, ((D j : ZMod p)^((p-1)/2))) = 1 := by
    rw [prod_pow,hprod,←pow_mul,(modulus_conditions i).2,ZMod.pow_card_sub_one_eq_one hyn]
  have sign : (-1 : ZMod p)^(∑ j ∈ S, characterBit i j) = 1 := by
    rw [← prod_pow_eq_pow_sum]
    calc
      _ = ∏ j ∈ S, (D j : ZMod p)^((p-1)/2) :=
        Finset.prod_congr rfl (fun j _ ↦ by rw [modular i j,residue_character])
      _ = 1 := hp
  rcases Nat.even_or_odd (∑ j ∈ S, characterBit i j) with he|ho
  · exact he
  · exact (ZMod.neg_one_ne_one (ho.neg_one_pow.symm.trans sign)).elim

#print axioms empty_of_product_square
end Erdos478.DiscriminantCharacters
