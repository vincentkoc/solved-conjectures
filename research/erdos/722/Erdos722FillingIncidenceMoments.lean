import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Counting ordered incidences with one or two distinct symmetries -/
namespace Erdos722.FillingIncidences
open Finset
open scoped Classical
noncomputable section
variable {G X : Type*} [Fintype G] [Fintype X]

/-- Count fixed objects either through the object or through the eligible symmetry. -/
theorem first_incidence (W : G → Prop) (R : G → X → Prop) :
    (∑ x, (univ.filter fun g => W g ∧ R g x).card)=
      ∑ g, if W g then Nat.card {x // R g x} else 0 := by
  classical
  calc
    _=∑ x, ∑ g, if W g ∧ R g x then 1 else 0 := by simp only [sum_boole,Nat.cast_id]
    _=∑ g, ∑ x, if W g ∧ R g x then 1 else 0 := sum_comm
    _=_ := by
      apply sum_congr rfl
      intro g _
      by_cases h : W g <;> simp [h,sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem count_pairs (S : Finset G) :
    (∑ g : G, ∑ h : G, if g∈S ∧ h∈S ∧ g≠h then 1 else 0)=S.card*(S.card-1) := by
  classical
  have row (g : G) : (∑ h : G, if g∈S ∧ h∈S ∧ g≠h then 1 else 0)=
      if g∈S then S.card-1 else 0 := by
    by_cases m : g∈S
    · rw [sum_boole,if_pos m,←card_erase_of_mem m]
      apply congrArg card
      ext h
      simp only [mem_filter,mem_univ,m,true_and,mem_erase]
      tauto
    · simp [m]
  simp_rw [row]
  simp

/-- The second falling-factorial moment counts ordered pairs of distinct eligible symmetries. -/
theorem second_incidence (W : G → Prop) (R : G → X → Prop) :
    (∑ x, let n := (univ.filter fun g => W g ∧ R g x).card; n*(n-1))=
      ∑ g, ∑ h, if W g ∧ W h ∧ g≠h then Nat.card {x // R g x ∧ R h x} else 0 := by
  classical
  let S (x : X) := univ.filter fun g => W g ∧ R g x
  let I (g h : G) (x : X) : ℕ := if g∈S x ∧ h∈S x ∧ g≠h then 1 else 0
  change (∑ x, (S x).card*((S x).card-1))=_
  calc
    _=∑ x, ∑ g, ∑ h, I g h x := by
      exact sum_congr rfl fun x _ => (count_pairs (S x)).symm
    _=∑ g, ∑ h, ∑ x, I g h x := by
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_comm
    _=_ := by
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro h _
      by_cases eligible : W g ∧ W h ∧ g≠h
      · rw [if_pos eligible]
        simp [I,S,eligible.1,eligible.2.1,eligible.2.2,sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
      · rw [if_neg eligible]
        apply sum_eq_zero
        intro x _
        dsimp only [I]
        apply if_neg
        rintro ⟨a,b,ne⟩
        exact eligible ⟨(mem_filter.mp a).2.1,(mem_filter.mp b).2.1,ne⟩

#print axioms first_incidence
#print axioms second_incidence
end
end Erdos722.FillingIncidences
