import Green51TradedCircuitCoordinates

/-! # Disjoint triples on the two sides of an odd circuit exchange -/

open scoped Pointwise

open Finset Green51CircuitTrades
open scoped Classical
namespace Green51CircuitSwitches

variable {I G : Type*} [DecidableEq I] [DecidableEq G]

def otherTriple (v : I ↪ G) (L : I → Finset G) (i : I) := insert (v i) (L i)

theorem other_triple_disjoint (C Z : Finset G) (v : I ↪ G) (L : I → Finset G) (i : I)
    (cz : Disjoint C Z) (sub : L i ⊆ Z) (out : v i ∉ C ∪ Z) : Disjoint C (otherTriple v L i) := by
  apply disjoint_left.mpr
  intro x xc xo
  rcases mem_insert.mp xo with rfl | xl
  · exact out (mem_union_left _ xc)
  · exact disjoint_left.mp cz xc (sub xl)

theorem other_triples_pairwise (Y : Finset I) (Z : Finset G) (v : I ↪ G) (L : I → Finset G)
    (sub : ∀ i ∈ Y,L i ⊆ Z) (out : ∀ i ∈ Y,v i ∉ Z) (sep : (Y : Set I).PairwiseDisjoint L) :
    (Y : Set I).PairwiseDisjoint (otherTriple v L) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro x xi xj
  rcases mem_insert.mp xi with rfl | il
  · rcases mem_insert.mp xj with e | jl
    · exact ne (v.injective e)
    · exact out i hi (sub j hj jl)
  · rcases mem_insert.mp xj with rfl | jl
    · exact out j hj (sub i hi il)
    · exact disjoint_left.mp (sep hi hj ne) il jl

theorem swapped_union (C : Finset G) (v : I ↪ G) (T L : I → Finset G) (P : Finset I) :
    swapped C v T L P = (C \ P.biUnion T) ∪ P.biUnion (otherTriple v L) := by
  ext x
  simp only [swapped,otherTriple,mem_union,mem_biUnion,mem_map,mem_insert]
  constructor
  · rintro ((base | ⟨i,ip,il⟩) | ⟨i,ip,eq⟩)
    · exact Or.inl base
    · exact Or.inr ⟨i,ip,Or.inr il⟩
    · exact Or.inr ⟨i,ip,Or.inl eq.symm⟩
  · rintro (base | ⟨i,ip,eq | il⟩)
    · exact Or.inl (Or.inl base)
    · exact Or.inr ⟨i,ip,eq.symm⟩
    · exact Or.inl (Or.inr ⟨i,ip,il⟩)

private theorem row_mem (Y P : Finset I) (T : I → Finset G) (py : P ⊆ Y)
    (sep : (Y : Set I).PairwiseDisjoint T) {i : I} (iy : i ∈ Y) {x : G} (xi : x ∈ T i) :
    x ∈ P.biUnion T ↔ i ∈ P := by
  constructor
  · intro h
    obtain ⟨j,jp,xj⟩ := mem_biUnion.mp h
    by_contra miss
    have ne : i ≠ j := fun eq => miss (eq ▸ jp)
    exact disjoint_left.mp (sep iy (py jp) ne) xi xj
  · intro h
    exact mem_biUnion.mpr ⟨i,h,xi⟩

theorem switched_trace (Y P : Finset I) (C : Finset G) (T U : I → Finset G) (py : P ⊆ Y)
    (tc : ∀ i ∈ Y,T i ⊆ C) (apart : ∀ i ∈ Y,Disjoint C (U i))
    (tr : (Y : Set I).PairwiseDisjoint T) (ur : (Y : Set I).PairwiseDisjoint U)
    (i : I) (iy : i ∈ Y) :
    (∀ x ∈ T i,x ∈ (C \ P.biUnion T) ∪ P.biUnion U ↔ i ∉ P) ∧
    (∀ x ∈ U i,x ∈ (C \ P.biUnion T) ∪ P.biUnion U ↔ i ∈ P) := by
  have dis : Disjoint C (P.biUnion U) := (disjoint_biUnion_right _ _ _).mpr (fun j hj => apart j (py hj))
  constructor
  · intro x hx
    have xc := tc i iy hx
    have outside := disjoint_left.mp dis xc
    simp [xc,outside,row_mem Y P T py tr iy hx]
  · intro x hx
    have xc : x ∉ C := fun h => disjoint_left.mp (apart i iy) h hx
    simp [xc,row_mem Y P U py ur iy hx]

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.other_triple_disjoint
#print axioms Green51CircuitSwitches.other_triples_pairwise
#print axioms Green51CircuitSwitches.swapped_union
#print axioms Green51CircuitSwitches.switched_trace
