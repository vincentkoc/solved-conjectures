import BondyUniversalPathBlocks

/-! Removing the added universal vertex from a Dirac cycle gives the exact path threshold. -/

open Finset SimpleGraph

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*}

/-- Add one universal vertex to a simple graph. -/
def coneGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, none => False
    | _, _ => True
  symm.symm
    | some _, some _ => G.adj_symm
    | none, none | some _, none | none, some _ => id
  loopless.irrefl x := by cases x <;> simp

private theorem some_list {l : List (Option V)} (h : none ∉ l) : ∃ t : List V, t.map some = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some v =>
      obtain ⟨t,ht⟩ := ih (by simpa using h)
      exact ⟨v :: t, by simp [ht]⟩

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem traceable_from_cone [Nonempty V]
    (dirac : ∀ (F : SimpleGraph (Option V)) [DecidableRel F.Adj], 3 ≤ Fintype.card (Option V) →
      (∀ z, (Fintype.card (Option V) + 1) / 2 ≤ F.degree z) →
      ∃ z, ∃ w : F.Walk z z, w.IsHamiltonianCycle)
    (degree : ∀ x, Fintype.card V ≤ 2 * G.degree x + 1) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  by_cases small : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp small
    exact ⟨Classical.choice ‹Nonempty V›,_,Walk.nil,Walk.IsHamiltonian.of_subsingleton⟩
  let F := coneGraph G
  let _ : DecidableRel F.Adj := Classical.decRel _
  have hn : 3 ≤ Fintype.card (Option V) := by rw [Fintype.card_option]; omega
  have bound (z : Option V) : (Fintype.card (Option V) + 1) / 2 ≤ F.degree z := by
    rw [Fintype.card_option, ← F.card_neighborFinset_eq_degree]
    cases z with
    | none =>
      have e : F.neighborFinset none = (univ : Finset V).map Function.Embedding.some := by
        ext x
        rw [F.mem_neighborFinset none x]
        cases x <;> simp [F,coneGraph]
      rw [e,card_map,card_univ]
      omega
    | some x =>
      have e : F.neighborFinset (some x) = insert none ((G.neighborFinset x).map Function.Embedding.some) := by
        ext z
        rw [F.mem_neighborFinset (some x) z]
        cases z <;> simp [F,coneGraph]
      rw [e,card_insert_of_notMem (by simp),card_map,G.card_neighborFinset_eq_degree]
      have := degree x
      omega
  obtain ⟨b,w,hw⟩ := dirac F hn bound
  let c := w.rotate none (hw.mem_support none)
  have cyc : c.IsHamiltonianCycle := hw.rotate (hw.mem_support none)
  let l := c.tail.support.dropLast
  have split : l ++ [none] = c.tail.support := by
    simpa only [Walk.getLast_support] using List.dropLast_append_getLast c.tail.support_ne_nil
  have nd := cyc.isHamiltonian_tail.isPath.support_nodup
  rw [← split,List.nodup_append] at nd
  have no : none ∉ l := fun hx => nd.2.2 none hx none (by simp) rfl
  obtain ⟨t,ht⟩ := some_list no
  have ch : t.IsChain G.Adj := by
    have := c.tail.isChain_adj_support
    rw [← split,← ht] at this
    exact (List.isChain_map (R := F.Adj) (some : V → Option V)).mp this.left_of_append
  have all (x : V) : x ∈ t := by
    have hx := cyc.isHamiltonian_tail.mem_support (some x)
    rw [← split,← ht] at hx
    simpa using hx
  have tn : t ≠ [] := List.ne_nil_of_mem (all (Classical.choice ‹Nonempty V›))
  let p := Walk.ofSupport t tn ch
  have nodup : t.Nodup := by
    have h := nd.1
    rw [← ht,List.nodup_map_iff (Option.some_injective V)] at h
    exact h
  exact ⟨_,_,p,(p.isPath_def.mpr (by simpa [p] using nodup)).isHamiltonian_of_mem
    (fun x => by simpa [p] using all x)⟩

#print axioms Arxiv.«2606.03696».SeparatorCycles.traceable_from_cone

end Arxiv.«2606.03696».SeparatorCycles
