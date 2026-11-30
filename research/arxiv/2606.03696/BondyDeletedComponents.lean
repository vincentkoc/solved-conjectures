import BondyLargeSeparatorPieces

/-! The component-count obstruction in the graph left after deleting vertices. -/

open Finset SimpleGraph

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem components_at_cutoff {k l : ℕ} (S : Finset V) (ks : k ≤ S.card)
    (sizes : S.card = k ∨ S.card + k ≤ G.minDegree + 1 ∨ k ≤ l)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) :
    Nat.card {c : (G.induce ((S:Set V)ᶜ)).ConnectedComponent // l ≤ c.supp.ncard} ≤ S.card := by
  classical
  let W := ((S:Set V)ᶜ : Set V)
  let H := G.induce W
  let J := {c : H.ConnectedComponent // l ≤ c.supp.ncard}
  let _ : Fintype J := Fintype.ofFinite J
  let A (j : J) : Finset V := j.val.supp.toFinset.map (Function.Embedding.subtype W)
  have eqc (j : J) : (A j).card = j.val.supp.ncard := by
    simp [A,Set.ncard_eq_toFinset_card']
  have mem (j : J) (x : W) : x.val ∈ A j ↔ x ∈ j.val.supp := by
    simp [A]
    constructor
    · rintro ⟨w,hw,e⟩
      have he : w=x := Subtype.ext e
      exact he ▸ hw
    · intro h
      exact ⟨x,h,rfl⟩
  have off (j : J) {x : V} (hx : x ∈ A j) : x ∈ W :=
    Finset.property_of_mem_map_subtype _ hx
  have disj : Pairwise (fun i j : J => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    let w : W := ⟨x,off i hi⟩
    have h₁ := (i.val.mem_supp_iff w).mp ((mem i w).mp hi)
    have h₂ := (j.val.mem_supp_iff w).mp ((mem j w).mp hj)
    exact hij (Subtype.ext (h₁.symm.trans h₂))
  change Nat.card J ≤ _
  rw [Nat.card_eq_fintype_card]
  apply separated_pieces G S ks A disj
  · intro i
    exact Finset.disjoint_left.mpr fun x hx hx' => off i hx' hx
  · intro i
    obtain ⟨x,hx⟩ := i.val.nonempty_supp
    exact ⟨x.val,(mem i x).mpr hx⟩
  · exact sizes.imp_right fun h => h.imp_right fun hl i => (eqc i).symm ▸ hl.trans i.property
  · intro i x hx y hxy
    by_cases hy : y ∈ S
    · exact mem_union_left _ hy
    apply mem_union_right
    let w : W := ⟨x,off i hx⟩
    let v : W := ⟨y,hy⟩
    exact (mem i v).mpr ((i.val.mem_supp_congr_adj (v := w) (w := v) hxy).mp ((mem i w).mp hx))
  · exact bound

theorem large_components_after_deletion {k : ℕ} (S : Finset V) (ks : k ≤ S.card)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) :
    Nat.card {c : (G.induce ((S:Set V)ᶜ)).ConnectedComponent // k ≤ c.supp.ncard} ≤ S.card :=
  components_at_cutoff G S ks (Or.inr (Or.inr le_rfl)) bound

theorem components_after_small_cut {k : ℕ} (S : Finset V) (ks : k ≤ S.card)
    (size : S.card = k ∨ S.card + k ≤ G.minDegree + 1)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) :
    Nat.card (G.induce ((S:Set V)ᶜ)).ConnectedComponent ≤ S.card := by
  let C := (G.induce ((S:Set V)ᶜ)).ConnectedComponent
  let e : C ≃ {c : C // 0 ≤ c.supp.ncard} :=
    ⟨fun c => ⟨c,Nat.zero_le _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  exact components_at_cutoff G S ks (size.imp_right Or.inl) bound

#print axioms Arxiv.«2606.03696».SeparatorCycles.components_at_cutoff
#print axioms Arxiv.«2606.03696».SeparatorCycles.components_after_small_cut
#print axioms Arxiv.«2606.03696».SeparatorCycles.large_components_after_deletion

end Arxiv.«2606.03696».SeparatorCycles
