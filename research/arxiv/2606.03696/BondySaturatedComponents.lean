import BondySaturatedPieceSize
import BondyTraceableComplement

/-! Quantitative Dirac bounds inside every component of a saturated cut. -/

open SimpleGraph Finset

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem saturated_component_dirac {k : ℕ} (S : Finset V) (hS : S.card = k)
    (sat : Nat.card (G.induce ((S:Set V)ᶜ)).ConnectedComponent = k)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) :
    ∀ c : (G.induce ((S:Set V)ᶜ)).ConnectedComponent, ∀ x : c.supp,
      c.supp.ncard ≤ 2 * (((G.induce ((S:Set V)ᶜ)).induce c.supp).degree x) + 1 := by
  classical
  let W := ((S:Set V)ᶜ : Set V)
  let H := G.induce W
  let C := H.ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  let A (c : C) : Finset V := c.supp.toFinset.map (Function.Embedding.subtype W)
  have member (c : C) (w : W) : w.val ∈ A c ↔ w ∈ c.supp := by
    simp [A]
    constructor
    · rintro ⟨z,hz,eq⟩
      exact (show z=w from Subtype.ext eq) ▸ hz
    · exact fun hw => ⟨w,hw,rfl⟩
  have away (c : C) {x : V} (hx : x ∈ A c) : x ∈ W :=
    Finset.property_of_mem_map_subtype _ hx
  have disj : Pairwise fun c d => Disjoint (A c) (A d) := by
    intro c d ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    let w : W := ⟨x,away _ hx⟩
    exact ne (((c.mem_supp_iff w).mp ((member c w).mp hx)).symm.trans
      ((d.mem_supp_iff w).mp ((member d w).mp hy)))
  have out (c : C) : Disjoint S (A c) :=
    Finset.disjoint_left.mpr fun _ hSx hcx => away _ hcx hSx
  have nz (c : C) : (A c).Nonempty := by
    obtain ⟨x,hx⟩ := c.nonempty_supp
    exact ⟨x.val,(member c x).mpr hx⟩
  have closed (c : C) (x : V) (hx : x ∈ A c) (y : V) (xy : G.Adj x y) : y ∈ S ∪ A c := by
    by_cases hy : y ∈ S
    · exact mem_union_left _ hy
    let w : W := ⟨x,away _ hx⟩
    let v : W := ⟨y,hy⟩
    exact mem_union_right _ ((member c v).mpr ((c.mem_supp_congr_adj (v := w) (w := v) xy).mp ((member c w).mp hx)))
  intro c x
  have size := saturated_piece_size G S hS (show Fintype.card C = k by simpa only [← Nat.card_eq_fintype_card] using sat)
    A disj out nz closed bound c
  have card : (A c).card = c.supp.ncard := by simp [A,H,W,Set.ncard_eq_toFinset_card']
  let K := H.induce c.supp
  let embed : c.supp ↪ V := (Function.Embedding.subtype c.supp).trans (Function.Embedding.subtype W)
  have sub : G.neighborFinset x.val.val ⊆ S ∪ ((K.neighborFinset x).map embed) := by
    intro y hy
    by_cases inside : y ∈ S
    · exact mem_union_left _ inside
    let w : W := ⟨y,inside⟩
    have adj := (G.mem_neighborFinset _ _).mp hy
    let z : c.supp := ⟨w,(c.mem_supp_congr_adj (v := x.val) (w := w) adj).mp x.property⟩
    exact mem_union_right _ (mem_map.mpr ⟨z,(K.mem_neighborFinset _ _).mpr adj,rfl⟩)
  have localCount := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map,G.card_neighborFinset_eq_degree,K.card_neighborFinset_eq_degree,hS] at localCount
  have degree := G.minDegree_le_degree x.val.val
  change c.supp.ncard ≤ 2*K.degree x + 1
  omega

#print axioms Arxiv.«2606.03696».SeparatorCycles.saturated_component_dirac

end Arxiv.«2606.03696».SeparatorCycles
