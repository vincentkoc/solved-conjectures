import Erdos478PrimeDigitCongruences
import Erdos478PrimeUnitLifts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! On every surviving row of reduced classes, the fresh prime-square
coordinate removes a fraction at least one over four times the prime. -/

namespace Erdos478.PrimeLengthSieve
open Finset
open scoped Classical
noncomputable section

def digitPool (q j : ℕ) [Fact q.Prime] : Finset (ZMod (q^2))ˣ :=
  (winningDigits q j).map ⟨primeDigitUnit q,digit_unit_injective⟩

theorem digit_pool_card {q j : ℕ} [Fact q.Prime] : (digitPool q j).card=(winningDigits q j).card :=
  card_map _

def missedValues {B : Type*} [Fintype B] (s : Finset B) : Finset B := univ \ s

theorem missed_values_card {B : Type*} [Fintype B] (s : Finset B) :
    (missedValues s).card+s.card=Fintype.card B := by
  simpa only [missedValues,card_univ] using card_sdiff_add_card_eq_card (subset_univ s)

theorem prime_row_bound {q j : ℕ} [hp : Fact q.Prime] (large : 5≤q)
    (pos : 0<j) (cop : (q-1).Coprime j) :
    4*q*(missedValues (digitPool q j)).card ≤ (4*q-1)*(q^2).totient := by
  have size := winning_digit_count (by omega : q≠2) pos cop
  rw [←digit_pool_card] at size
  have total := missed_values_card (digitPool q j)
  rw [ZMod.card_units_eq_totient] at total
  have ph : (q^2).totient=q*(q-1) := by
    rw [Nat.totient_prime_pow hp.out (by decide : 0<2)]
    simp
  have lost : (q^2).totient ≤ q*(4*(digitPool q j).card) := by
    rw [ph]
    apply Nat.mul_le_mul_left
    omega
  have one : 4*q=(4*q-1)+1 := by omega
  nlinarith [congrArg (fun x : ℕ => 4*q*x) total,congrArg (·*(q^2).totient) one]

def survivingRows {A B : Type*} [Fintype B] (s : Finset A) (p : A → Finset B) : Finset (A×B) :=
  (s ×ˢ univ).filter fun z => z.2∉p z.1

theorem surviving_rows_card {A B : Type*} [Fintype B] (s : Finset A) (p : A → Finset B) :
    (survivingRows s p).card=∑ x∈s,(missedValues (p x)).card := by
  classical
  calc
    _ = ∑ z∈s ×ˢ (univ : Finset B), if z.2∉p z.1 then (1:ℕ) else 0 := by
      simp only [survivingRows,sum_boole,Nat.cast_id]
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro x _
      have sets : univ.filter (fun y : B => y∉p x)=(univ \ p x) := by ext y; simp
      simpa only [sum_boole,Nat.cast_id,missedValues] using congrArg Finset.card sets

#print axioms digitPool
#print axioms digit_pool_card
#print axioms missedValues
#print axioms missed_values_card
#print axioms prime_row_bound
#print axioms survivingRows
#print axioms surviving_rows_card
end
end Erdos478.PrimeLengthSieve
