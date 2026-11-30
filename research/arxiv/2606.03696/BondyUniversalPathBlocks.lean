import BondyDeletedComponents

/-! Assemble disjoint paths using universal vertices between consecutive paths. -/

open SimpleGraph

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def vertexBlock (b : V × List V) : List V := b.1 :: b.2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem chain_blocks (bs : List (V × List V))
    (hub : ∀ b ∈ bs, ∀ x, b.1 ≠ x → G.Adj b.1 x)
    (path : ∀ b ∈ bs, b.2.IsChain G.Adj) (unique : (bs.flatMap vertexBlock).Nodup) :
    (bs.flatMap vertexBlock).IsChain G.Adj := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons] at unique ⊢
    obtain ⟨left,right,disj⟩ := List.nodup_append.mp unique
    apply List.IsChain.append
    · apply (path b (by simp)).cons
      intro x hx
      exact hub b (by simp) x fun e => (List.nodup_cons.mp left).1 (e ▸ List.mem_of_mem_head? hx)
    · exact ih (fun c hc => hub c (by simp [hc])) (fun c hc => path c (by simp [hc])) right
    · intro x hx y hy
      cases bs with
      | nil => simp at hy
      | cons c cs =>
        have ey : c.1 = y := by simpa [vertexBlock] using hy
        subst y
        apply SimpleGraph.Adj.symm
        apply hub c (by simp) x
        intro eq
        exact disj x (List.mem_of_mem_getLast? hx) c.1 (by simp [vertexBlock]) eq.symm

omit [DecidableRel G.Adj] in
theorem cycle_from_universal_blocks (bs : List (V × List V))
    (hub : ∀ b ∈ bs, ∀ x, b.1 ≠ x → G.Adj b.1 x)
    (path : ∀ b ∈ bs, b.2.IsChain G.Adj) (unique : (bs.flatMap vertexBlock).Nodup)
    (cover : ∀ x, x ∈ bs.flatMap vertexBlock) (hn : 3 ≤ Fintype.card V) :
    ∃ a, ∃ w : G.Walk a a, w.IsHamiltonianCycle := by
  let l := bs.flatMap vertexBlock
  have hl : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (cover x)
  have len : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup unique, hl, Finset.card_univ]
  have nonempty : l ≠ [] := by intro h; simp [h] at len; omega
  have hc := chain_blocks G bs hub path unique
  let p := Walk.ofSupport l nonempty hc
  have ispath : p.IsPath := p.isPath_def.mpr (by simpa [p] using unique)
  have plen : p.length = l.length - 1 := Walk.length_ofSupport nonempty hc
  have ends : l.head nonempty ≠ l.getLast nonempty := by
    intro e
    have hnil := ispath.nil_iff_eq.mpr e
    have hzero := Walk.length_eq_zero_iff.mpr hnil
    omega
  have u : ∀ x, l.head nonempty ≠ x → G.Adj (l.head nonempty) x := by
    cases bs with
    | nil => simp [l] at nonempty
    | cons b bs => simpa [l,vertexBlock] using hub b (by simp)
  let w := p.cons ((u _ ends).symm)
  have wl : w.length = Fintype.card V := by simp only [w,Walk.length_cons]; omega
  have cycle : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [w] using ispath, wl ▸ hn⟩
  exact ⟨_,w,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨cycle,wl⟩⟩

#print axioms Arxiv.«2606.03696».SeparatorCycles.cycle_from_universal_blocks

end Arxiv.«2606.03696».SeparatorCycles
