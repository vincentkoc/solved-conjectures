import Green51DistinctStarColumns

/-! # A three-edge path supplies a repeated colour or two new coordinates -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

def Discount (Q : V → V → Word n) (T : Finset V) (U : Submodule F (Word n)) : Prop :=
  ∃ k : ℕ,0< k ∧ ∃ B⊆T,B.card=2*k ∧ ∃ z∈U,Reaches Q B z k

theorem path_step (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (T : Finset V) (U : Submodule F (Word n)) (large : 4≤ T.card) :
    Discount Q T U ∨ ∃ c∈T,∃ (I : Finset V) (S : Submodule F (Word n)),I⊆T.erase c ∧
      2≤ I.card ∧ Module.finrank F S=Module.finrank F U+I.card ∧
      ∀ z∈S,∃ J⊆I,z+(∑ j∈J,Q c j)∈U := by
  classical
  by_cases has : ∃ i∈T,∃ j∈T,i≠j ∧ U.mkQ (Q i j)=0
  · obtain ⟨i,it,j,jt,ij,zero⟩ := has
    exact Or.inl ⟨1,by decide,{i,j},insert_subset it (singleton_subset_iff.mpr jt),card_pair ij,
      Q i j,(Submodule.Quotient.mk_eq_zero U).mp zero,Reaches.edge i j ij⟩
  have nz {i j} (it : i∈T) (jt : j∈T) (ij : i≠j) : U.mkQ (Q i j)≠0 :=
    fun h => has ⟨i,it,j,jt,ij,h⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 4)≤ Fintype.card T by simpa using large)
  let v (i : Fin 4) : V := (f i).val
  have vmem (i : Fin 4) : v i∈T := (f i).property
  have ne {i j : Fin 4} (ij : i≠j) : v i≠v j := fun e => ij (f.injective (Subtype.ext e))
  let q (i j : Fin 4) := U.mkQ (Q (v i) (v j))
  have qsym (i j) : q i j=q j i := congrArg U.mkQ (sym _ _)
  have nonzero {i j : Fin 4} (ij : i≠j) : q i j≠0 := nz (vmem i) (vmem j) (ne ij)
  by_cases eq : q 0 1=q 2 3
  · have dis : Disjoint ({v 0,v 1}:Finset V) {v 2,v 3} := by
      apply disjoint_left.mpr
      intro x h k
      simp only [mem_insert,mem_singleton] at h k
      rcases h with rfl|rfl <;> rcases k with hl|hl <;> exact (ne (by decide)) hl
    have inside : Q (v 0) (v 1)+Q (v 2) (v 3)∈U := (Submodule.Quotient.mk_eq_zero U).mp (by
      change U.mkQ (_+_)=0
      rw [map_add,show U.mkQ (Q (v 0) (v 1))=U.mkQ (Q (v 2) (v 3)) from eq,ZModModule.add_self])
    refine Or.inl ⟨2,by decide,_,union_subset (insert_subset (vmem 0) (singleton_subset_iff.mpr (vmem 1)))
      (insert_subset (vmem 2) (singleton_subset_iff.mpr (vmem 3))),?_,_,inside,
      union_word (Reaches.edge _ _ (ne (by decide))) (Reaches.edge _ _ (ne (by decide))) dis⟩
    rw [card_union_of_disjoint dis,card_pair (ne (by decide)),card_pair (ne (by decide))]
  · right
    have fork {c i j : Fin 4} (ic : i≠c) (jc : j≠c) (distinct : q c i≠q c j) := independent_fork Q T U
      (mem_erase.mpr ⟨ne ic,vmem i⟩) (mem_erase.mpr ⟨ne jc,vmem j⟩) (nonzero ic.symm) (nonzero jc.symm) distinct
    by_cases middle : q 0 1=q 1 2
    · refine ⟨v 2,vmem 2,fork (i:=1) (j:=3) (by decide) (by decide) ?_⟩
      rwa [qsym 2 1,←middle]
    · refine ⟨v 1,vmem 1,fork (i:=0) (j:=2) (by decide) (by decide) ?_⟩
      rwa [qsym 1 0]

end Green51BoundaryRank

#print axioms Green51BoundaryRank.path_step
