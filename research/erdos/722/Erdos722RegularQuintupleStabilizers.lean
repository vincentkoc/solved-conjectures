import Erdos722RegularBlockCosets
import Mathlib.Data.Nat.Prime.Basic

/-! In a five-element block, every nontrivial stabilizing translation has order five. -/
namespace Erdos722.RegularPacking
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem quintuple_fixed_cap {g : G} (other : g≠1) :
    (fixedBlocks g 5).card ≤ Fintype.card G / 5 := by
  by_cases h : orderOf g ∣ 5
  · have cases := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
    have eq := cases.resolve_left fun e => other (orderOf_eq_one_iff.mp e)
    simpa [eq] using fixed_blocks_card_le g 5
  · simp [fixed_blocks_empty g h]

theorem quintuple_coprime_free {g : G} (other : g≠1) (cop : (Fintype.card G).Coprime 5) :
    fixedBlocks g 5=∅ := by
  apply fixed_blocks_empty
  intro h
  have e := Nat.dvd_gcd (orderOf_dvd_card (x:=g)) h
  rw [cop] at e
  exact other (orderOf_eq_one_iff.mp (Nat.dvd_one.mp e))

#print axioms quintuple_fixed_cap
#print axioms quintuple_coprime_free
end
end Erdos722.RegularPacking
