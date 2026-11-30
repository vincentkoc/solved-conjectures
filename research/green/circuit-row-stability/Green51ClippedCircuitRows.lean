import Green51CircuitUnionBudget

/-! # Restricting parity presentations and recognizing disjoint three-point rows -/

open scoped Pointwise

open Finset Green51CircuitMatching
open scoped BigOperators Classical symmDiff
namespace Green51RowPacking

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

theorem clipped_bits (S : I → Finset V) (K : Finset V) (P : Finset I) :
    bits (fun i => S i\K) P=bits S P\K := by
  induction P using Finset.induction with
  | empty => simp [bits]
  | insert i P hi ih =>
    rw [show bits (fun j => S j\K) (insert i P)=(S i\K) ∆ bits (fun j => S j\K) P from fold_insert hi,
      show bits S (insert i P)=S i ∆ bits S P from fold_insert hi,ih]
    ext x
    by_cases h : x∈K <;> simp [mem_symmDiff,h]

theorem tight_rows (S : I → Finset V) (T : Finset I) (k : ℕ) (small : ∀ i∈T,(S i).card≤k)
    (sat : k*T.card≤(T.biUnion S).card) :
    (T : Set I).PairwiseDisjoint S ∧ ∀ i∈T,(S i).card=k := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert i T hi ih =>
    have si := small i (mem_insert_self i T)
    have st : ∀ j∈T,(S j).card≤k := fun j h => small j (mem_insert_of_mem h)
    have cap := (card_biUnion_le (s:=T) (t:=S)).trans (sum_le_sum (s:=T) st)
    simp only [sum_const,nsmul_eq_mul] at cap
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one] at sat
    have budget := card_union_add_card_inter (S i) (T.biUnion S)
    have rest : k*T.card≤(T.biUnion S).card := by nlinarith only [cap,si,sat,budget]
    have dis : Disjoint (S i) (T.biUnion S) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by nlinarith only [cap,si,sat,budget]))
    obtain ⟨pair,eq⟩ := ih st rest
    have sep (j : I) (hj : j∈T) : Disjoint (S i) (S j) := (disjoint_biUnion_right _ _ _).mp dis j hj
    constructor
    · intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|at'
      · rcases mem_insert.mp hb with rfl|bt
        · exact False.elim (ab rfl)
        · exact sep b bt
      · rcases mem_insert.mp hb with rfl|bt
        · exact (sep a at').symm
        · exact pair at' bt ab
    · intro j hj
      rcases mem_insert.mp hj with rfl|jt
      · nlinarith only [cap,si,sat,budget]
      · exact eq j jt

theorem triple_expansion (S : I → Finset V) (P : Finset I) (pair : (P : Set I).PairwiseDisjoint S)
    (three : ∀ i∈P,(S i).card=3) : (bits S P).card=3*P.card := by
  have identity (T : Finset I) (sep : (T : Set I).PairwiseDisjoint S) : bits S T=T.biUnion S := by
    induction T using Finset.induction with
    | empty => simp [bits]
    | insert i T hi ih =>
      have st : (T : Set I).PairwiseDisjoint S := fun _ ha _ hb ne =>
        sep (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne
      have dis : Disjoint (S i) (T.biUnion S) := (disjoint_biUnion_right _ _ _).mpr (fun j hj =>
        sep (mem_insert_self _ _) (mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
      rw [show bits S (insert i T)=S i ∆ bits S T from fold_insert hi,ih st,symmDiff_eq_union dis,biUnion_insert]
  rw [identity _ pair,card_biUnion pair,sum_congr rfl three]
  simp [Nat.mul_comm]

end Green51RowPacking

#print axioms Green51RowPacking.clipped_bits
#print axioms Green51RowPacking.tight_rows
#print axioms Green51RowPacking.triple_expansion
