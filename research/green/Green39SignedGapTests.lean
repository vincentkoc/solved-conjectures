import Green39SpacingBoxes
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Inclusion and exclusion for a family of disjoint two-gap tests -/

open Finset Green39HoleGapMarginal
open scoped Classical

namespace Green39SignedGapTests

def left (m t : ℕ) (b : Fin 3) := if b=1 then m-t-1 else m
def right (t : ℕ) (b : Fin 3) := if b=0 then 0 else t
def sign (b : Fin 3) : ℝ := if b=2 then -1 else 1
noncomputable def indicator (P : Prop) : ℝ := if P then 1 else 0

theorem single (m t x y : ℕ) :
    indicator (obstruction m t x y) =
      ∑ b : Fin 3, sign b * indicator (left m t b ≤ x ∧ right t b ≤ y) := by
  have weaker : m-t-1 ≤ m := by omega
  by_cases h : m ≤ x <;> by_cases g : m-t-1 ≤ x <;> by_cases r : t ≤ y <;>
    simp [Fin.sum_univ_three, sign, indicator, left, right, obstruction, h, g, r]
  all_goals omega

variable {J ι : Type*} [Fintype J]

def thresholds (m t : ℕ) (b : J → Fin 3) : J ⊕ J → ℕ :=
  Sum.elim (fun j => left m t (b j)) (fun j => right t (b j))

theorem expand (e : J ⊕ J → ι) (f : ι → ℕ) (m t : ℕ) :
    indicator (∀ i, obstruction m t (f (e (.inl i))) (f (e (.inr i)))) =
      ∑ b : J → Fin 3, (∏ i, sign (b i)) *
        indicator (∀ a, thresholds m t b a ≤ f (e a)) := by
  classical
  have all (P : J → Prop) : (∏ i, indicator (P i))=indicator (∀ i, P i) := by
    simp [indicator, prod_boole]
  rw [← all]
  simp_rw [single]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib,all]
  have equiv : (∀ i, left m t (b i) ≤ f (e (.inl i)) ∧ right t (b i) ≤ f (e (.inr i))) ↔
      (∀ a, thresholds m t b a ≤ f (e a)) := by
    constructor
    · intro h a; cases a with
      | inl j => exact (h j).1
      | inr j => exact (h j).2
    · intro h i; exact ⟨h (.inl i),h (.inr i)⟩
  rw [equiv]

theorem exact_count [Fintype ι] [DecidableEq ι] (e : J ⊕ J ↪ ι) (n m t : ℕ)
    (room : ∀ b : J → Fin 3, (∑ a, thresholds m t b a) ≤ n) :
    ((((univ : Finset ι).finsuppAntidiag n).filter (fun f =>
      ∀ i, obstruction m t (f (e (.inl i))) (f (e (.inr i))))).card:ℝ) =
      ∑ b : J → Fin 3, (∏ i, sign (b i)) * tail (Fintype.card ι) n (∑ a, thresholds m t b a) := by
  classical
  let S := (univ : Finset ι).finsuppAntidiag n
  have sum_card (P : (ι →₀ ℕ) → Prop) [DecidablePred P] : (∑ f ∈ S, indicator (P f))=((S.filter P).card:ℝ) := by
    calc
      _ = ∑ f ∈ S, if P f then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro f _
        by_cases h : P f <;> simp [indicator,h]
      _ = _ := sum_boole _ _
  change ((S.filter _).card:ℝ) = _
  rw [← sum_card (fun f => ∀ i, obstruction m t (f (e (.inl i))) (f (e (.inr i))))]
  simp_rw [expand e]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← mul_sum, sum_card, Green39SpacingBoxes.count e _ _ (room b)]

#print axioms single
#print axioms expand
#print axioms exact_count

end Green39SignedGapTests
