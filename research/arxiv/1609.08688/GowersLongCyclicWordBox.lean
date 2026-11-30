import GowersLongFiniteRealization
import GowersLongCoordinateWords

/-! # Cyclically symmetrizing three ordered coordinate projections -/

open Finset
namespace Arxiv.«1609.08688».TypeClasses

/-- Rotating an ordered box in the three factors of a lexicographic cube gives
equal coordinate alphabet sizes. This is the cyclic product of Gowers and Long. -/
theorem cyclic_box {A : Type*} [Fintype A] [LinearOrder A] (d : Fin 3 → ℕ)
    (x : A → (c : Fin 3) → Fin (d c))
    (hx : ∀ a b, a < b → ∃ i j : Fin 3, i ≠ j ∧ x a i < x b i ∧ x a j < x b j) :
    Fintype.card A ^ 3 ≤ maximalLength (∏ i, d i) := by
  let Q (c : Fin 3) := Lex ((i : Fin 3) → Fin (d (c+i)))
  have hc (c : Fin 3) : Fintype.card (Q c) = ∏ i, d i := by
    change Fintype.card ((i : Fin 3) → Fin (d (c+i))) = _
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Equiv.prod_comp (Equiv.addLeft c) d
  let rank (c : Fin 3) := (Fintype.orderIsoFinOfCardEq (Q c) (hc c)).symm
  let project (v : Lex (Fin 3 → A)) (c : Fin 3) : Q c :=
    toLex (fun i => x (ofLex v i) (c+i))
  let cube (v : Lex (Fin 3 → A)) (c : Fin 3) := rank c (project v c)
  have maps (v w : Lex (Fin 3 → A)) (h : v < w) : lt₂ (cube v) (cube w) := by
    obtain ⟨k,same,hi⟩ := h
    obtain ⟨a,b,hab,ha,hb⟩ := hx _ _ hi
    have lifts (c : Fin 3) (hcoord : x (ofLex v k) c < x (ofLex w k) c) :
        cube v (c-k) < cube w (c-k) := by
      apply (rank (c-k)).strictMono
      refine ⟨k,?_,?_⟩
      · intro j hj
        exact congrArg (fun u => x u (c-k+j)) (same j hj)
      · change x (ofLex v k) (c-k+k) < x (ofLex w k) (c-k+k)
        rw [sub_add_cancel]
        exact hcoord
    exact ⟨a-k,b-k,fun e => hab (by simpa only [sub_add_cancel] using congrArg (fun u : Fin 3 => u+k) e),lifts a ha,lifts b hb⟩
  have result := card_le_original cube maps
  change Fintype.card (Fin 3 → A) ≤ _ at result
  simpa using result

/-- Any family of ordered words has a cubic realization controlled by the sizes of
its three coordinate images. -/
theorem word_projection_bound {A B : Type*} [LinearOrder A] [LinearOrder B] {k : ℕ}
    (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (W : Finset (Lex (Fin k → A))) :
    W.card^3 ≤ maximalLength (∏ j, (W.image (projection t j)).card) := by
  simpa using cyclic_box (fun j => (W.image (projection t j)).card) (compressed t W)
    (fun _ _ h => compressed_increasing ht h)

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.cyclic_box
#print axioms Arxiv.«1609.08688».TypeClasses.word_projection_bound
