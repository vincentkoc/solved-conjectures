import Green51ResidualSubsetCount
import Green51CircuitUnionBudget

/-! # A row-count tradeoff for parity-contracted covering systems -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51HigherCircuitCovers
open scoped Classical BigOperators
namespace Green51SparseDirections

variable {I V E : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E] [Fintype I]

theorem residual_tradeoff (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (k h : ℕ) (sc : ∀ i,S i ⊆ C) (az : ∀ i,A i ⊆ Z)
    (cover : ∀ P ⊆ C,P.card = k → ∃ i,P ⊆ S i)
    (contract : ∀ P,(bits S P).card ≤ P.card + (bits A P).card) :
    ∃ w : ℕ,(2 * h + 1) * C.card ≤ (h + 1) * (C.card + Z.card + w) ∧
      w.choose k ≤ Fintype.card I * h.choose k := by
  classical
  obtain ⟨X,_,_,cost,clipped⟩ := extend_rows C univ ∅ S h (empty_subset _)
  let U := X.biUnion S
  let W := C \ U
  have uc : U ⊆ C := biUnion_subset.mpr (fun i _ => sc i)
  have used : (h + 1) * X.card ≤ U.card := by simpa [U] using cost
  have used' := used.trans (card_le_card uc)
  have vertices : W.card + U.card = C.card := card_sdiff_add_card_eq_card uc
  have cap := union_bound S A X (fun P _ => contract P)
  have z := card_le_card (biUnion_subset.mpr (fun i (_ : i ∈ X) => az i))
  have occ : U.card ≤ X.card + Z.card := cap.trans (Nat.add_le_add_left z _)
  have scaled := Nat.mul_le_mul_left (h + 1) occ
  have total := congrArg (fun a : ℕ => (h + 1) * a) vertices
  refine ⟨W.card,by nlinarith only [scaled,total,used',vertices],?_⟩
  exact count_subsets W S k h (fun P pw ps => cover P (pw.trans sdiff_subset) ps)
    (fun i => clipped i (mem_univ i))

end Green51SparseDirections

#print axioms Green51SparseDirections.residual_tradeoff
