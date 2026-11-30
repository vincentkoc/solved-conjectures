import FeitThompsonPrimeRowFactors
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-! # Local obstructions to an exceptional Feit–Thompson prime pair -/

open Finset
namespace FeitThompsonPrimeConjecture.PrimeRows

open scoped Classical in
/-- Zero accounts for primality of the argument. Elements of order `p` certify
a prime factor of the first cyclotomic quotient. -/
noncomputable def forbidden (p ℓ : ℕ) : Finset (ZMod ℓ) :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    insert 0 ((univ.filter fun u : (ZMod ℓ)ˣ => orderOf u = p).image Units.val)
  else ∅

theorem local_card {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) :
    (forbidden p ℓ).card = if p ∣ ℓ - 1 then p else 1 := by
  classical
  let : Fact ℓ.Prime := ⟨hℓ⟩
  rw [forbidden, dif_pos hℓ, card_insert_of_notMem, card_image_of_injective _ Units.val_injective]
  · by_cases h : p ∣ ℓ-1
    · rw [if_pos h, IsCyclic.card_orderOf_eq_totient, Nat.totient_prime hp]
      · have := hp.pos
        omega
      · rwa [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
    · rw [if_neg h]
      have hem : univ.filter (fun u : (ZMod ℓ)ˣ => orderOf u = p) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        have hd : orderOf u ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
        rw [(mem_filter.mp hu).2, ZMod.card_units_eq_totient, Nat.totient_prime hℓ] at hd
        exact h hd
      simp [hem]
  · intro h
    obtain ⟨u, _, hu⟩ := mem_image.mp h
    exact u.ne_zero hu

theorem factor_free_avoids {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime) (hℓ : ℓ.Prime)
    (hlt : ℓ < q) (hfree : ¬ℓ ∣ row q p) : (q : ZMod ℓ) ∉ forbidden p ℓ := by
  classical
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [forbidden, dif_pos hℓ]
  intro h
  rcases mem_insert.mp h with hz | hw
  · have e := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    omega
  · obtain ⟨u, hu, he⟩ := mem_image.mp hw
    have ho : orderOf (q : ZMod ℓ) = p := by
      rw [← he, orderOf_units]
      exact (mem_filter.mp hu).2
    exact hfree ((prime_divisor_test hq.two_le hp hℓ).mpr (Or.inr ho))

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.local_card
#print axioms FeitThompsonPrimeConjecture.PrimeRows.factor_free_avoids
