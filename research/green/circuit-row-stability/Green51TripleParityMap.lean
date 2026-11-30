import Green51CircuitUnionBudget

/-! # The linear map given by all ordered three-coordinate parity checks -/

open scoped Pointwise

open Finset Green51CircuitMatching
open scoped BigOperators Classical symmDiff
namespace Green51RowPacking

variable {I : Type*} [Fintype I] [DecidableEq I]

def tripleCode (P : Finset I) : Finset (I × I × I) :=
  (P ×ˢ (univ ×ˢ univ)) ∆ ((univ ×ˢ (P ×ˢ univ)) ∆ (univ ×ˢ (univ ×ˢ P)))

theorem triple_word (P : Finset I) : bits (fun i : I => tripleCode {i}) P=tripleCode P := by
  classical
  induction P using Finset.induction with
  | empty => simp [bits,tripleCode]
  | insert i P hi ih =>
    rw [show bits (fun j : I => tripleCode {j}) (insert i P)=tripleCode {i} ∆ bits (fun j : I => tripleCode {j}) P from fold_insert hi,ih]
    ext v
    have sep (x : I) : ¬(x=i ∧ x∈P) := fun ⟨eq,h⟩ => hi (eq ▸ h)
    have one := sep v.1
    have two := sep v.2.1
    have three := sep v.2.2
    simp only [tripleCode,mem_symmDiff,mem_product,mem_univ,mem_insert,mem_singleton,true_and,and_true]
    grind only

theorem triple_size (P : Finset I) :
    (tripleCode P).card=P.card^3+3*P.card*((univ\P).card)^2 := by
  classical
  let Q := univ\P
  let A := P ×ˢ (P ×ˢ P)
  let B := P ×ˢ (Q ×ˢ Q)
  let C := Q ×ˢ (P ×ˢ Q)
  let D := Q ×ˢ (Q ×ˢ P)
  have word : tripleCode P=(A∪B)∪(C∪D) := by
    ext v
    simp only [tripleCode,A,B,C,D,Q,mem_symmDiff,mem_union,mem_product,mem_sdiff,mem_univ,true_and,and_true]
    tauto
  have ab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v
    simp only [A,B,Q,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have cd : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro v
    simp only [C,D,Q,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have split : Disjoint (A∪B) (C∪D) := by
    rw [Finset.disjoint_left]
    intro v
    simp only [A,B,C,D,Q,mem_union,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  rw [word,card_union_of_disjoint split,card_union_of_disjoint ab,card_union_of_disjoint cd]
  simp only [A,B,C,D,Q,card_product]
  ring

end Green51RowPacking

#print axioms Green51RowPacking.triple_word
#print axioms Green51RowPacking.triple_size
