import Green51PackedRowRemainder
import Green51ColumnIncidenceStability

/-! # Recovering the paired label coordinates of a nearly extremal circuit presentation -/

open scoped Pointwise

open Finset Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51RowPacking

variable {I V E : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E]

structure Packing (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E) (defect : ℕ) where
  removed : Finset V
  removed_sub : removed⊆C
  removed_bound : removed.card≤4*defect
  rows : Finset I
  disjoint_rows : (rows : Set I).PairwiseDisjoint (fun i => S i\removed)
  triple_size : ∀ i∈rows,(S i\removed).card=3
  missing_positions : C.card≤3*rows.card+40*defect+285
  label_budget : Z.card≤2*rows.card+27*defect+189
  gain : ∀ P⊆rows,2*P.card≤(bits A P).card
  missing_labels : (Z\privateColumns A rows Z).card≤4*(Z.card-2*rows.card)
  deficient : (rows.filter (fun i => (A i∩privateColumns A rows Z).card<2)).card≤4*(Z.card-2*rows.card)

theorem row_structure [Fintype I] (C : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sc : ∀ i,S i⊆C) (az : ∀ i,A i⊆Z) (pair : ∀ P⊆C,P.card=2 → ∃ i,P⊆S i)
    (contract : ∀ P,(bits S P).card≤P.card+(bits A P).card) (D : ℕ)
    (close : 3*Z.card+3≤2*C.card+D) : Nonempty (Packing C Z S A D) := by
  classical
  obtain ⟨K,kc,kbound,X,sep,sz,cb,zb,gain⟩ := triple_packing C Z S A sc az pair contract
  have label := nonprivate_bound A X Z 2 (fun i _ => az i) gain
  have deficient := deficient_rows A X Z 2 (fun i _ => az i) gain
  exact ⟨⟨K,kc,by omega,X,sep,sz,by omega,by omega,gain,by omega,deficient⟩⟩

end Green51RowPacking

#print axioms Green51RowPacking.row_structure
