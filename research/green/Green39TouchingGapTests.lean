import Green39SpacingBoxUnions
import Green39HoleGapMarginal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-! # Adjacent obstructions and a disjoint family of ordinary gap tests -/

open Finset Green39HoleGapMarginal
open scoped Classical

namespace Green39TouchingGapTests

def lft (m t : ℕ) (b : Bool) := if b then m else m-t-1
def rgt (t : ℕ) (b : Bool) := if b then 0 else t

theorem choice_iff (m t x y : ℕ) : obstruction m t x y ↔
    ∃ b : Bool, lft m t b ≤ x ∧ rgt t b ≤ y := by
  simp [obstruction,lft,rgt,Bool.exists_bool,or_comm]

variable {J ι : Type*} [Fintype J]

abbrev Layout (J : Type*) := Fin 3 ⊕ (J ⊕ J)
abbrev Choices (J : Type*) := Bool × Bool × (J → Bool)

def load (m t : ℕ) (b : Choices J) : Layout J → ℕ :=
  Sum.elim (![(lft m t b.1), max (rgt t b.1) (lft m t b.2.1), rgt t b.2.1])
    (Sum.elim (fun i => lft m t (b.2.2 i)) (fun i => rgt t (b.2.2 i)))

theorem mass {m t : ℕ} (inside : t < m) (b : Choices J) :
    (2*m-t-2) + Fintype.card J*(m-1) ≤ ∑ a, load m t b a := by
  have triple : 2*m-t-2 ≤ lft m t b.1+max (rgt t b.1) (lft m t b.2.1)+rgt t b.2.1 := by
    rcases b with ⟨u,v,h⟩
    cases u <;> cases v <;> simp [lft,rgt] <;> omega
  have ordinary (j : J) : m-1 ≤ lft m t (b.2.2 j)+rgt t (b.2.2 j) := by
    cases b.2.2 j <;> simp [lft,rgt]
    all_goals omega
  have total : Fintype.card J*(m-1) ≤ (∑ i, lft m t (b.2.2 i)) + ∑ i, rgt t (b.2.2 i) := by
    simpa [sum_add_distrib] using (sum_le_sum (s:=univ) (fun j _ => ordinary j))
  simpa [load,Fintype.sum_sum_type,Fin.sum_univ_three,Nat.add_assoc] using Nat.add_le_add triple total

def event (m t : ℕ) (e : Layout J → ι) (f : ι → ℕ) : Prop :=
  obstruction m t (f (e (.inl 0))) (f (e (.inl 1))) ∧
    obstruction m t (f (e (.inl 1))) (f (e (.inl 2))) ∧
      ∀ j, obstruction m t (f (e (.inr (.inl j)))) (f (e (.inr (.inr j))))

theorem upper [Fintype ι] [DecidableEq ι] [Nonempty ι] (e : Layout J ↪ ι) (n m t : ℕ)
    (inside : t < m) :
    (((univ : Finset ι).finsuppAntidiag n).filter (fun f : ι →₀ ℕ => event m t e f)).card ≤
      (4*2^(Fintype.card J)) * tail (Fintype.card ι) n (2*m-t-2+Fintype.card J*(m-1)) := by
  classical
  have selects (f : ι →₀ ℕ) (hf : event m t e f) :
      ∃ b : Choices J, ∀ a, load m t b a ≤ f (e a) := by
    obtain ⟨one,two,rest⟩ := hf
    obtain ⟨u,hu,hu'⟩ := (choice_iff ..).mp one
    obtain ⟨v,hv,hv'⟩ := (choice_iff ..).mp two
    choose b hb using (fun i => (choice_iff ..).mp (rest i))
    refine ⟨⟨u,v,b⟩, ?_⟩
    intro a
    cases a with
    | inl a =>
      fin_cases a
      · exact hu
      · exact max_le hu' hv
      · exact hv'
    | inr a =>
      cases a with
      | inl i => exact (hb i).1
      | inr i => exact (hb i).2
  have le := Green39SpacingBoxUnions.upper e (load m t) (fun f : ι →₀ ℕ => event m t e f)
    (n:=n) Fintype.card_pos (mass inside) selects
  simpa [Choices, Fintype.card_fun, ← Nat.mul_assoc] using le

#print axioms choice_iff
#print axioms mass
#print axioms upper

end Green39TouchingGapTests
