import Green39ExpansionQuotients
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Realizing a divisor of a finite abelian group order

The elementary induction uses Cauchy's theorem and the inverse image of a subgroup
in the quotient by a prime-order cyclic subgroup.
-/

open Finset
open scoped Classical

namespace Green39CriticalDivisors

universe u

theorem realize (m : ℕ) : ∀ (G : Type u) [Fintype G] [AddCommGroup G],
    0 < m → m ∣ Fintype.card G → ∃ H : AddSubgroup G,Nat.card H=m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ mp divides
    classical
    by_cases one : m=1
    · exact ⟨⊥,by simp [one]⟩
    let p := m.minFac
    have prime : p.Prime := Nat.minFac_prime one
    let _ : Fact p.Prime := ⟨prime⟩
    have pd : p ∣ m := Nat.minFac_dvd _
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G:=G) p (pd.trans divides)
    let K := AddSubgroup.zmultiples x
    have cardK : Nat.card K=p := (Nat.card_zmultiples x).trans hx
    let l := m/p
    have ml : p*l=m := Nat.mul_div_cancel' pd
    have lp : 0 < l := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,Nat.mul_zero] at ml
      omega
    have lt : l < m := calc
      l = 1*l := (Nat.one_mul _).symm
      _ < p*l := Nat.mul_lt_mul_of_pos_right prime.one_lt lp
      _ = m := ml
    have dims : Fintype.card G=p*Fintype.card (G ⧸ K) := by
      have card := K.card_eq_card_quotient_mul_card_addSubgroup
      rw [cardK] at card
      simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using card
    obtain ⟨c,ec⟩ := divides
    have dl : l ∣ Fintype.card (G ⧸ K) := by
      refine ⟨c,Nat.eq_of_mul_eq_mul_left prime.pos ?_⟩
      rw [←dims,ec,←ml,Nat.mul_assoc]
    obtain ⟨L,hl⟩ := ih l lt (G ⧸ K) lp dl
    exact ⟨L.comap (QuotientAddGroup.mk' K),(Green39ExpansionQuotients.comap_card K L).trans (by rw [cardK,hl,ml])⟩

#print axioms realize

end Green39CriticalDivisors
