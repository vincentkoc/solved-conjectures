import Green51ResidualEdgeColours

/-! # Two disjoint edges of the same residual colour use two units of slack -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

theorem meeting_or_pair (Q : V → V → Word n) (T : Finset V) (U : Submodule F (Word n)) :
    (∀ i∈T,∀ j∈T,i≠j → ∀ a∈T,∀ b∈T,a≠b → U.mkQ (Q i j)=U.mkQ (Q a b) →
      i=a ∨ i=b ∨ j=a ∨ j=b) ∨
      ∃ B⊆T,B.card=4 ∧ ∃ z∈U,Reaches Q B z 2 := by
  classical
  by_contra! h
  obtain ⟨i,it,j,jt,ij,a,at',b,bt,ab,eq,ia,ib,ja,jb⟩ := h.1
  have dis : Disjoint ({i,j}:Finset V) {a,b} := by
    apply disjoint_left.mpr
    intro x hx hz
    simp only [mem_insert,mem_singleton] at hx hz
    rcases hx with rfl|rfl <;> rcases hz with zz|zz <;> contradiction
  let B := ({i,j}:Finset V) ∪ {a,b}
  have bt' : B⊆T := union_subset (insert_subset it (singleton_subset_iff.mpr jt))
    (insert_subset at' (singleton_subset_iff.mpr bt))
  have size : B.card=4 := by dsimp only [B];rw [card_union_of_disjoint dis,card_pair ij,card_pair ab]
  have inside : Q i j+Q a b∈U := (Submodule.Quotient.mk_eq_zero U).mp (by
    change U.mkQ (Q i j+Q a b)=0
    rw [map_add,eq,ZModModule.add_self])
  exact h.2 B bt' size _ inside (union_word (Reaches.edge (Q:=Q) i j ij) (Reaches.edge (Q:=Q) a b ab) dis)

theorem discount_remove (Q : V → V → Word n) (T B : Finset V) (U : Submodule F (Word n))
    {slack k : ℕ} (ctrl : Allows Q T U slack) (bt : B⊆T) (size : B.card=2*k)
    {z : Word n} (zu : z∈U) (w : Reaches Q B z k) :
    k≤ slack ∧ Allows Q (T\B) U (slack-k) := by
  have charge := ctrl _ bt _ zu _ w
  refine ⟨by omega,?_⟩
  intro Y yt v vu l h
  have dis : Disjoint Y B := disjoint_left.mpr (fun _ hy hb => (mem_sdiff.mp (yt hy)).2 hb)
  have both := ctrl _ (union_subset (yt.trans sdiff_subset) bt) _ (U.add_mem vu zu) _ (union_word h w dis)
  rw [card_union_of_disjoint dis] at both
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.meeting_or_pair
#print axioms Green51BoundaryRank.discount_remove
