import Green51OddMatchingWalks
import Green51MatchingSharedOutputs

/-! # Fixed matchings and uniformly chosen adjacent pairs -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching
open scoped BigOperators
namespace Green51PrivateMatchingMixing

inductive Plan where
  | fixed (M : Finset Edge)
  | cycle (w : Walk)

def select : Plan → Fin 5 → Finset Edge
  | .fixed M,_ => M
  | .cycle w,i => {w i,w (i+1)}

def focus : Plan → Plan
  | .fixed _ => .fixed ∅
  | .cycle w => .cycle w

def active : Plan → ℚ
  | .fixed _ => 0
  | .cycle _ => 1

variable {β : Type*} [DecidableEq β]

def Admissible (Q : Edge → Finset β) : Plan → Prop
  | .fixed M => IsMatching M
  | .cycle w => Valid w ∧ ∀ i,bits Q {w i,w (i+1)}=∅

def gain (Q : Edge → Finset β) (v : Plan) : ℚ :=
  ((select v 0).card:ℚ)-((bits Q (select v 0)).card:ℚ)

theorem select_matching {Q : Edge → Finset β} {v : Plan} (h : Admissible Q v) (i : Fin 5) :
    IsMatching (select v i) := by
  cases v with
  | fixed M => exact h
  | cycle w => exact walk_matching h.1 i

theorem focused_matching {Q : Edge → Finset β} {v : Plan} (h : Admissible Q v) (i : Fin 5) :
    IsMatching (select (focus v) i) := by
  cases v with
  | fixed M => simp [focus,select,IsMatching]
  | cycle w => exact walk_matching h.1 i

theorem local_difference {Q : Edge → Finset β} {v : Plan} (h : Admissible Q v) (i : Fin 5) :
    ((select v i).card:ℚ)-((bits Q (select v i)).card:ℚ) = gain Q v := by
  cases v with
  | fixed M => rfl
  | cycle w =>
    simp only [gain,select,card_pair (h.1 i).1,card_pair (h.1 0).1,h.2,card_empty]

theorem focused_size {Q : Edge → Finset β} {v : Plan} (h : Admissible Q v) (i : Fin 5) :
    ((select (focus v) i).card:ℚ)=2*active v := by
  cases v with
  | fixed M => simp [focus,select,active]
  | cycle w => simp [focus,select,active,(h.1 i).1]

theorem focused_empty {Q : Edge → Finset β} {v : Plan} (h : Admissible Q v) (i : Fin 5) :
    bits Q (select (focus v) i)=∅ := by
  cases v with
  | fixed M => simp [focus,select,bits]
  | cycle w => exact h.2 i

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.select_matching
#print axioms Green51PrivateMatchingMixing.focused_matching
#print axioms Green51PrivateMatchingMixing.local_difference
#print axioms Green51PrivateMatchingMixing.focused_size
#print axioms Green51PrivateMatchingMixing.focused_empty
