import BondyUniversalPathPartition

/-! Bondy's degree bound makes every longest cycle spanning for traceable components behind
a sufficiently small set of universal vertices. -/

open SimpleGraph Finset

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each connected component of the induced complement has a spanning path. -/
def TraceablePieces (S : Finset V) : Prop :=
  let H := G.induce ((S : Set V)ᶜ)
  ∀ c : H.ConnectedComponent, ∃ u v : c.supp, ∃ p : (H.induce c.supp).Walk u v, p.IsHamiltonian

theorem hamiltonian_at_cut {k : ℕ} (S : Finset V) (ks : k ≤ S.card)
    (size : S.card = k ∨ S.card + k ≤ G.minDegree + 1)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree)
    (hub : ∀ s ∈ S, ∀ x, s ≠ x → G.Adj s x) (trace : TraceablePieces G S)
    (hn : 3 ≤ Fintype.card V) : ∃ a, ∃ w : G.Walk a a, w.IsHamiltonianCycle := by
  classical
  let W := ((S:Set V)ᶜ : Set V)
  let H := G.induce W
  let C := H.ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  choose u v p hp using trace
  let embed (c : C) (x : c.supp) : V := x.val.val
  let l (c : C) := (p c).support.map (embed c)
  apply universal_path_partition G S hub l
  · intro c
    exact List.isChain_map_of_isChain (embed c) (fun _ _ h => h) (p c).isChain_adj_support
  · intro c
    apply (hp c).isPath.support_nodup.map
    exact fun _ _ e => Subtype.ext (Subtype.ext e)
  · intro i x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact w.val.property
  · intro c d ne x hx hy
    obtain ⟨w,_,hw⟩ := List.mem_map.mp hx
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hy
    have eq : w.val = z.val := Subtype.ext (hw.trans hz.symm)
    exact ne (((c.mem_supp_iff w.val).mp w.property).symm.trans
      ((congrArg H.connectedComponentMk eq).trans ((d.mem_supp_iff z.val).mp z.property)))
  · intro x hx
    let w : W := ⟨x,hx⟩
    let c := H.connectedComponentMk w
    let z : c.supp := ⟨w,rfl⟩
    exact ⟨c,List.mem_map.mpr ⟨z,(hp c).mem_support z,rfl⟩⟩
  · simpa only [← Nat.card_eq_fintype_card] using components_after_small_cut G S ks size bound
  · exact hn

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem cycle_bound {a : V} {w : G.Walk a a} (hw : w.IsCycle) :
    w.length ≤ Fintype.card V := by
  have hp := hw.isPath_tail.length_lt
  have eq := Walk.length_tail_add_one hw.not_nil
  omega

theorem original_at_universal_cut {k : ℕ} (S : Finset V) (ks : k ≤ S.card)
    (size : S.card = k ∨ S.card + k ≤ G.minDegree + 1)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree)
    (hub : ∀ s ∈ S, ∀ x, s ≠ x → G.Adj s x) (trace : TraceablePieces G S)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference) :
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ k := by
  have hn := hC.three_le_length.trans (cycle_bound G hC)
  obtain ⟨b,w,hw⟩ := hamiltonian_at_cut G S ks size bound hub trace hn
  have bounded : BddAbove G.cycleLengths := ⟨Fintype.card V, by
    rintro n ⟨x,p,hp,rfl⟩
    exact cycle_bound G hp⟩
  have lower : w.length ≤ G.circumference := le_csSup bounded ⟨b,w,hw.isCycle,rfl⟩
  have eq : C.length = Fintype.card V := by
    have := hw.length_eq
    have := cycle_bound G hC
    omega
  have allC := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hC,eq⟩
  intro u
  exact False.elim (u.property (allC.mem_support u.val))

#print axioms Arxiv.«2606.03696».SeparatorCycles.hamiltonian_at_cut
#print axioms Arxiv.«2606.03696».SeparatorCycles.original_at_universal_cut

end Arxiv.«2606.03696».SeparatorCycles
