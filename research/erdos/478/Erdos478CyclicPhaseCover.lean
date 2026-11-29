import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # A cyclic set meeting every three consecutive positions -/
namespace Erdos478.ConditionalFactorialInformation
open Finset
noncomputable section

theorem cyclic_triples_cover {m : ℕ} (G : Finset ℕ)
    (hit : ∀ a < m, ∃ j < 3,(a+j)%m∈G) : m≤3*G.card := by
  classical
  let j (a : ℕ) := if h : a < m then (hit a h).choose else 0
  have spec (a : ℕ) (ha : a < m) : j a<3 ∧ (a+j a)%m∈G := by
    simp only [j,dif_pos ha]
    exact (hit a ha).choose_spec
  let f (a : ℕ) := ((a+j a)%m,j a)
  have maps (a : ℕ) (ha : a∈range m) : f a∈G ×ˢ range 3 :=
    mem_product.mpr ⟨(spec a (mem_range.mp ha)).2,mem_range.mpr (spec a (mem_range.mp ha)).1⟩
  have inj : Set.InjOn f (range m:Set ℕ) := by
    intro a ha b hb eq
    have e := congrArg Prod.fst eq
    have ej := congrArg Prod.snd eq
    change j a=j b at ej
    change (a+j a)%m=(b+j b)%m at e
    rw [ej] at e
    have ev : a%m=b%m := Nat.ModEq.add_right_cancel' _ e
    simpa only [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] using ev
  simpa only [card_range,card_product,Nat.mul_comm G.card 3] using card_le_card_of_injOn f maps inj

#print axioms cyclic_triples_cover
end
end Erdos478.ConditionalFactorialInformation
