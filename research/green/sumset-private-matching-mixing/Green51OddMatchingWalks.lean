import Green51SixPairBitMasks
import Green51FourMatchingReadout

/-! # Monochromatic five-step walks of disjoint edges in the star cases -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency Green51MatchingParityExtremum
namespace Green51PrivateMatchingMixing

abbrev Walk := Fin 5 → Edge

def Valid (w : Walk) : Prop :=
  ∀ i, w i ≠ w (i+1) ∧ Disjoint (endpoints (w i)) (endpoints (w (i+1)))

theorem walk_matching {w : Walk} (h : Valid w) (i : Fin 5) : IsMatching {w i,w (i+1)} := by
  intro a ha b hb ne
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | exact (ne rfl).elim | exact (h i).2 | exact (h i).2.symm

private def pentagons : Fin 6 → Walk :=
  ![![(0,1),(0,2),(2,2),(2,1),(1,1)],
    ![(0,0),(0,2),(1,0),(1,1),(2,1)],
    ![(0,0),(0,1),(1,1),(1,0),(3,1)],
    ![(0,1),(0,2),(1,0),(1,2),(2,0)],
    ![(0,0),(0,1),(3,0),(2,2),(2,1)],
    ![(0,0),(0,2),(2,2),(2,0),(1,2)]]

theorem star_walk (u : Mask) (hu : u∈stars) :
    ∃ w : Walk, Valid w ∧ ∀ i, u.getLsbD (edgeIndex (w i)) = false := by
  have tab : stars.all (fun v => decide (∃ j : Fin 6,
      (∀ i, pentagons j i ≠ pentagons j (i+1) ∧ Disjoint (endpoints (pentagons j i)) (endpoints (pentagons j (i+1)))) ∧
      ∀ i, v.getLsbD (edgeIndex (pentagons j i))=false)) = true := by decide +kernel
  obtain ⟨j,ok,clear⟩ := of_decide_eq_true (List.all_eq_true.mp tab u hu)
  exact ⟨pentagons j,ok,clear⟩

def tripleWalk (b : Factor) : Walk := fun i => edgeAt b (![0,1,2,0,1] i)

theorem triple_walk : ∀ b : Factor, Valid (tripleWalk b) := by
  unfold Valid
  decide +kernel

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.walk_matching
#print axioms Green51PrivateMatchingMixing.star_walk
#print axioms Green51PrivateMatchingMixing.triple_walk
