import Green51RestrictedRowSyndromes

/-! # Choosing an edge label on every pair of residual points -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching Green51SixBlocks
open scoped Classical
namespace Green51BoundaryRank

variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

theorem restricted_map (W S : Finset α) :
    (restricted W S).map (Function.Embedding.subtype (·∈W))=S∩W := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hj).2,j.property⟩
  · intro hx
    obtain ⟨hs,hw⟩ := mem_inter.mp hx
    exact mem_map.mpr ⟨⟨x,hw⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

theorem clean_rows (C W : Finset α) (Z : Finset β) (S : κ → Finset α) (A : κ → Finset β)
    (wc : W⊆C) (pair : ∀ P⊆C,P.card=2 → ∃ i,P⊆S i)
    (clean : ∀ i,(S i∩W).card≤2) :
    ∃ Q : (↑W : Type _) → (↑W : Type _) → Word Z.card,(∀ i j,Q i j=Q j i) ∧
      ∀ i j,i≠j → ∃ u,restricted W (S u)={i,j} ∧ coded Z (A u)=Q i j := by
  classical
  let f : (↑W : Type _) ↪ α := Function.Embedding.subtype _
  have rows (P : Finset (↑W : Type _)) (size : P.card=2) : ∃ u, restricted W (S u)=P := by
    have wp : P.map f⊆W := by intro x hx;obtain ⟨j,_,rfl⟩ := mem_map.mp hx;exact j.property
    obtain ⟨u,inc⟩ := pair (P.map f) (wp.trans wc) (by simpa only [card_map] using size)
    have subset : P⊆restricted W (S u) := fun j hj => mem_filter.mpr ⟨mem_univ _,inc (mem_map.mpr ⟨j,hj,rfl⟩)⟩
    have cnt := congrArg Finset.card (restricted_map W (S u))
    simp only [card_map] at cnt
    exact ⟨u,(Finset.eq_of_subset_of_card_le subset (by have h := clean u;omega)).symm⟩
  let value (P : Finset (↑W : Type _)) : Word Z.card :=
    if hp : P.card=2 then coded Z (A (Classical.choose (rows P hp))) else 0
  let Q (i j : W) := value {i,j}
  have sym (i j : W) : Q i j=Q j i := congrArg value (pair_comm i j)
  have realize (i j : W) (ij : i≠j) :
      ∃ u,restricted W (S u)={i,j} ∧ coded Z (A u)=Q i j := by
    have two : ({i,j}:Finset (↑W : Type _)).card=2 := card_pair ij
    refine ⟨Classical.choose (rows _ two),Classical.choose_spec (rows _ two),?_⟩
    simp [Q,value,two]
  exact ⟨Q,sym,realize⟩

end Green51BoundaryRank

#print axioms Green51BoundaryRank.restricted_map
#print axioms Green51BoundaryRank.clean_rows
