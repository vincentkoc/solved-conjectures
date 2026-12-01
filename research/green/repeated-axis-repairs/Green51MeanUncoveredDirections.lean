import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Counting failed choices by their targets -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51RepeatedAxes

theorem choose_light {P Z : Type*} [Fintype P] [Nonempty P] [DecidableEq P] [DecidableEq Z]
    (U : Finset Z) (bad : Z → Finset P) (bound : ℕ) (cap : ∀ z ∈ U,(bad z).card ≤ bound) :
    ∃ p : P,(U.filter fun z => p ∈ bad z).card * Fintype.card P ≤ bound*U.card := by
  classical
  let load (p : P) := (U.filter fun z => p ∈ bad z).card
  obtain ⟨p,_,low⟩ := exists_min_image (univ : Finset P) load univ_nonempty
  have total : ∑ p : P,load p = ∑ z ∈ U,(bad z).card := by
    simp only [load,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro z hz
    simp
  refine ⟨p,?_⟩
  calc _ = ∑ _a : P,load p := by simp [load,Nat.mul_comm]
       _ ≤ ∑ a : P,load a := sum_le_sum low
       _ = ∑ z ∈ U,(bad z).card := total
       _ ≤ ∑ _z ∈ U,bound := sum_le_sum cap
       _ = _ := by simp [Nat.mul_comm]

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.choose_light
