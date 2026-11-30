import Green51FourParityTests
import Green51EncodedMatchingBias

/-! # Reading four private coordinates on all fifteen perfect matchings -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
namespace Green51MatchingParityExtremum

def edgeMarks {β : Type*} [DecidableEq β] (Q : Edge → Finset β) (z : β) : Finset Edge :=
  univ.filter fun e => z∈Q e

theorem admissible_outputs {β : Type*} [DecidableEq β] (P : Finset β) (σ : Fin 4 ≃ (↑P : Type _))
    (Q : Edge → Finset β) (sub : ∀ e, Q e ⊆ P)
    (expand : ∀ M, IsMatching M → M.card≤(bits Q M).card) :
    let u (i : Fin 4) := encode (edgeMarks Q (σ i).val)
    admissible (u 0) (u 1) (u 2) (u 3) = true := by
  dsimp only
  let u (i : Fin 4) := encode (edgeMarks Q (σ i).val)
  have read (i : Fin 4) (e : Edge) : (u i).getLsbD (edgeIndex e) = decide ((σ i).val∈Q e) := by
    simp [u,read_encode,edgeMarks]
  have f (b : Factor) : frame (u 0) (u 1) (u 2) (u 3)
      (edgeIndex (edgeAt b 0)) (edgeIndex (edgeAt b 1)) (edgeIndex (edgeAt b 2))=true := by
    apply frame_of_weights
    have h := every_frame_grows P σ Q sub expand b
    have reindex : ![fun i => (u i).getLsbD (edgeIndex (edgeAt b 0)),
        fun i => (u i).getLsbD (edgeIndex (edgeAt b 1)),
        fun i => (u i).getLsbD (edgeIndex (edgeAt b 2))] =
        fun j i => decide ((σ i).val∈Q (edgeAt b j)) := by
      funext j i
      fin_cases j <;> apply read
    rw [reindex]
    exact h
  change admissible (u 0) (u 1) (u 2) (u 3) = true
  simp only [admissible,Bool.and_eq_true,and_assoc]
  exact ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14⟩

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.admissible_outputs
