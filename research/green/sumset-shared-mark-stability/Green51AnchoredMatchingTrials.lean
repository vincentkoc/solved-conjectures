import Green51MatchingTrialPlans
import Green51MatchingWalkSelections

/-! # One perfect matching anchoring five trials on six vertices -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51SharedMarkStability Green51PrivateMatchingMixing
open scoped BigOperators
namespace Green51MatchingCycleProbes

inductive Test where
  | anchored (v : Plan)
  | triple (u : Fin 20)

def alternatives : Test → Fin 6 → Finset Edge
  | .anchored v => Fin.cases (matching 0) (select v)
  | .triple u => trial u

def focusSet : Test → Finset Edge
  | .anchored (.fixed _) => ∅
  | .anchored (.cycle w) => {w 0,w (0+1)}
  | .triple u => {innerEdge u 0}

def Sound : Test → Prop
  | .anchored (.fixed M) => IsMatching M
  | .anchored (.cycle w) => Valid w
  | .triple _ => True

theorem anchored_matching (m : Test) (ok : Sound m) (j : Fin 6) : IsMatching (alternatives m j) := by
  cases m with
  | triple u => exact trial_matching u j
  | anchored v =>
    refine Fin.cases (motive:=fun k => IsMatching (alternatives (.anchored v) k)) (factors 0).2 ?_ j
    intro i
    cases v with
    | fixed M => exact ok
    | cycle w => exact walk_matching ok i

theorem probe_matching (m : Test) (ok : Sound m) : IsMatching (focusSet m) := by
  cases m with
  | triple u => exact Green51SharedMarkStability.probe_matching (some u)
  | anchored v =>
    cases v with
    | fixed M => simp [focusSet,IsMatching]
    | cycle w => exact walk_matching ok 0

theorem probe_slot (m : Test) : focusSet m=∅ ∨ ∃ j,focusSet m=alternatives m j := by
  cases m with
  | triple u => exact Or.inr ⟨0,(first_singleton u).symm⟩
  | anchored v =>
    cases v with
    | fixed M => exact Or.inl rfl
    | cycle w => exact Or.inr ⟨1,rfl⟩

theorem cycle_varies (w : Walk) (ok : Valid w) (H : Finset Edge) :
    ∃ i,sees H (select (.cycle w) i)=false := by
  have pair (a b : Edge) (ab : a≠b) :
      sees H {a,b} = (decide (a∈H) ^^ decide (b∈H)) := by
    by_cases ha : a∈H <;> by_cases hb : b∈H <;>
      simp [sees,insert_inter_of_mem,insert_inter_of_notMem,ha,hb,ab]
  have odd_cycle : ∀ f : Fin 5 → Bool, ∃ i, (f i ^^ f (i+1))=false := by decide +kernel
  obtain ⟨i,hi⟩ := odd_cycle (fun i => decide (w i∈H))
  exact ⟨i,(pair _ _ (ok i).1).trans hi⟩

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.anchored_matching
#print axioms Green51MatchingCycleProbes.probe_matching
#print axioms Green51MatchingCycleProbes.probe_slot
#print axioms Green51MatchingCycleProbes.cycle_varies
