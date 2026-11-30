import Mathlib

/-! # Independent binary sampling on a finite set -/

open Finset

namespace Green39WeightedSubsetAverage

variable {X : Type*}

noncomputable def avg (p q : ℝ) (S : Finset X) (f : Finset X → ℝ) : ℝ :=
  ∑ A∈S.powerset, p^A.card*q^(S.card-A.card)*f A

@[simp] theorem avg_empty (p q : ℝ) (f : Finset X → ℝ) : avg p q ∅ f=f ∅ := by simp [avg]

theorem avg_insert [DecidableEq X] (p q : ℝ) {x : X} {S : Finset X} (out : x∉S)
    (f : Finset X → ℝ) :
    avg p q (insert x S) f = avg p q S (fun A => q*f A+p*f (insert x A)) := by
  unfold avg
  rw [sum_powerset_insert out,←sum_add_distrib]
  apply sum_congr rfl
  intro A ha
  have sub := mem_powerset.mp ha
  have miss : x∉A := fun h => out (sub h)
  have le := card_le_card sub
  rw [card_insert_of_notMem out,card_insert_of_notMem miss]
  rw [show S.card+1-A.card=S.card-A.card+1 by omega,show S.card+1-(A.card+1)=S.card-A.card by omega]
  rw [pow_succ,pow_succ]
  ring

theorem avg_mono {p q : ℝ} (pp : 0≤p) (qp : 0≤q) (S : Finset X)
    {f g : Finset X → ℝ} (h : ∀ A⊆S, f A≤g A) : avg p q S f≤avg p q S g := by
  unfold avg
  exact sum_le_sum fun A ha => mul_le_mul_of_nonneg_left (h A (mem_powerset.mp ha)) (by positivity)

#print axioms avg_insert
#print axioms avg_mono

end Green39WeightedSubsetAverage
