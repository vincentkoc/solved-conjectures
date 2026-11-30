import FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles

/-! The minimum-degree hypothesis bounds the number of large pieces behind a separator. -/

open Finset SimpleGraph

namespace Arxiv.«2606.03696».SeparatorCycles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem piece_degree (S A : Finset V) (hA : A.Nonempty)
    (closed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ S ∪ A) :
    G.minDegree + 1 ≤ S.card + A.card := by
  obtain ⟨x,hx⟩ := hA
  have inc : insert x (G.neighborFinset x) ⊆ S ∪ A := by
    intro y hy
    rcases mem_insert.mp hy with rfl | adj
    · exact mem_union_right _ hx
    · exact closed x hx y ((G.mem_neighborFinset x y).mp adj)
  have cnt := (card_le_card inc).trans (card_union_le S A)
  have hself : x ∉ G.neighborFinset x := by simp
  rw [card_insert_of_notMem hself,G.card_neighborFinset_eq_degree] at cnt
  exact (Nat.add_le_add_right (G.minDegree_le_degree x) 1).trans cnt

private theorem cut_numeric {k s t δ n : ℕ} (ks : k ≤ s) (kt : s = k ∨ k ≤ t)
    (count : s + (s+1)*t ≤ n) (degree : δ+1 ≤ s+t)
    (bound : ((n:ℝ)+k*(k-1))/(k+1) ≤ δ) : False := by
  have hc : (s:ℝ)+(s+1)*t ≤ n := by exact_mod_cast count
  have hd : (δ:ℝ)+1 ≤ s+t := by exact_mod_cast degree
  have hs : (k:ℝ) ≤ s := by exact_mod_cast ks
  have prod : 0 ≤ ((s:ℝ)-k)*(t-k) := by
    rcases kt with e | ht
    · subst s; simp
    · exact mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (by exact_mod_cast ht))
  have hb := (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp bound
  nlinarith [prod,
    mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sub_nonneg.mpr hd)]

theorem separated_pieces {ι : Type*} [Fintype ι] {k : ℕ}
    (S : Finset V) (ks : k ≤ S.card) (A : ι → Finset V)
    (disj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (outside : ∀ i, Disjoint S (A i)) (nzA : ∀ i, (A i).Nonempty)
    (sizes : S.card = k ∨ S.card + k ≤ G.minDegree + 1 ∨ ∀ i, k ≤ (A i).card)
    (closed : ∀ i, ∀ x ∈ A i, ∀ y, G.Adj x y → y ∈ S ∪ A i)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) :
    Fintype.card ι ≤ S.card := by
  classical
  by_contra! excess
  have nz : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset ι) (fun j => (A j).card) univ_nonempty
  have du : Disjoint S (univ.biUnion A) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact Finset.disjoint_left.mp (outside j) hx hj
  have union_card := Finset.card_le_univ (S ∪ univ.biUnion A)
  rw [card_union_of_disjoint du, card_biUnion (fun j _ l _ hjl => disj hjl)] at union_card
  have lower : Fintype.card ι * (A i).card ≤ ∑ j, (A j).card := by
    simpa using (Finset.sum_le_sum (s := (univ : Finset ι)) fun j hj => hi j hj)
  have hd := piece_degree G S (A i) (nzA i) (closed i)
  have ht : S.card = k ∨ k ≤ (A i).card := by
    rcases sizes with e | deg | large
    · exact Or.inl e
    · exact Or.inr (by omega)
    · exact Or.inr (large i)
  apply cut_numeric ks ht _ hd bound
  exact (Nat.add_le_add_left ((Nat.mul_le_mul_right _ excess).trans lower) _).trans union_card

theorem separated_large_pieces {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset V) (ks : k ≤ S.card) (A : ι → Finset V)
    (disj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (outside : ∀ i, Disjoint S (A i)) (large : ∀ i, k ≤ (A i).card)
    (closed : ∀ i, ∀ x ∈ A i, ∀ y, G.Adj x y → y ∈ S ∪ A i)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) :
    Fintype.card ι ≤ S.card :=
  separated_pieces G S ks A disj outside (fun i => card_pos.mp (hk.trans (large i)))
    (Or.inr (Or.inr large)) closed bound

#print axioms Arxiv.«2606.03696».SeparatorCycles.separated_pieces
#print axioms Arxiv.«2606.03696».SeparatorCycles.piece_degree
#print axioms Arxiv.«2606.03696».SeparatorCycles.separated_large_pieces

end Arxiv.«2606.03696».SeparatorCycles
