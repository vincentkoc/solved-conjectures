import Green51ColumnIncidenceStability

/-! # Choosing two private label positions for each good row -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51RowPacking
open scoped BigOperators Classical
namespace Green51CircuitTrades

variable {I E : Type*} [DecidableEq I] [DecidableEq E]

theorem private_pairs (A : I → Finset E) (X : Finset I) (Z : Finset E)
    (az : ∀ i∈X,A i⊆Z) (gain : ∀ P⊆X,2*P.card≤(bits A P).card) :
    ∃ Y⊆X,X.card≤Y.card+4*(Z.card-2*X.card) ∧ ∃ L : I → Finset E,
      (∀ i∈Y,L i⊆A i ∧ (L i).card=2) ∧ (Y : Set I).PairwiseDisjoint L ∧
      (∀ i∈Y,A i∩Y.biUnion L=L i) ∧ (Y.biUnion L).card=2*Y.card := by
  classical
  let U := privateColumns A X Z
  let Y := X.filter (fun i => 2≤(A i∩U).card)
  have sub : Y⊆X := filter_subset _ _
  have eq : X\Y=X.filter (fun i => (A i∩U).card<2) := by
    ext i
    by_cases hi : i∈X <;> simp [Y,hi]
  have few := deficient_rows A X Z 2 az gain
  have count := card_sdiff_add_card_eq_card sub
  rw [eq] at count
  change (X.filter (fun i => (A i∩U).card<2)).card≤_ at few
  choose P ps pn using fun i : (↑Y : Type _) => exists_subset_card_eq (show 2≤(A i.val∩U).card from (mem_filter.mp i.property).2)
  let L (i : I) := if hi : i∈Y then P ⟨i,hi⟩ else ∅
  have private' (i : I) (hi : i∈Y) : L i⊆A i∩U := by simpa [L,hi] using ps ⟨i,hi⟩
  have size (i : I) (hi : i∈Y) : (L i).card=2 := by simpa [L,hi] using pn ⟨i,hi⟩
  have single (i j : I) (hi : i∈Y) (hj : j∈Y) (v : E) (h : v∈L i) (hit : v∈A j) : i=j := by
    have p := mem_inter.mp (private' i hi h)
    have inc := (mem_filter.mp p.2).2
    by_contra ne
    have many : 1<(incident A X v).card := one_lt_card_iff.mpr
      ⟨i,j,mem_filter.mpr ⟨sub hi,p.1⟩,mem_filter.mpr ⟨sub hj,hit⟩,ne⟩
    omega
  have dis : (Y : Set I).PairwiseDisjoint L := by
    intro i hi j hj ne
    exact disjoint_left.mpr (fun v vi vj => ne (single i j hi hj v vi (mem_inter.mp (private' j hj vj)).1))
  refine ⟨Y,sub,by omega,L,fun i hi => ⟨(private' i hi).trans inter_subset_left,size i hi⟩,dis,?_,?_⟩
  · intro i hi
    ext v
    constructor
    · intro h
      obtain ⟨a,j⟩ := mem_inter.mp h
      obtain ⟨w,wy,vl⟩ := mem_biUnion.mp j
      exact single w i wy hi v vl a ▸ vl
    · intro h
      exact mem_inter.mpr ⟨(mem_inter.mp (private' i hi h)).1,mem_biUnion.mpr ⟨i,hi,h⟩⟩
  · rw [card_biUnion dis,sum_congr rfl size]
    simp [Nat.mul_comm]

end Green51CircuitTrades

#print axioms Green51CircuitTrades.private_pairs
