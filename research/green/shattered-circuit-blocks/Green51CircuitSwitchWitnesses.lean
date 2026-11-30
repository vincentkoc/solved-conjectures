import Green51CircuitTradeFamilies
import Green51CircuitSwitchBlocks
import Green51SystematicTradeMasks

/-! # Realizing prescribed triples inside an actual shortest circuit -/

open scoped Pointwise

open Finset Green51CircuitTrades Green53ParityThreshold Green51GirthFrame
open scoped BigOperators Classical
namespace Green51CircuitSwitches

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

structure SwitchWitness (D : Finset G) where
  circuit : Finset G
  shortest : ShortestOddCircuit D circuit
  rows : Finset D
  before : D → Finset G
  after : D → Finset G
  before_sub : ∀ i ∈ rows,before i ⊆ circuit
  after_sub : ∀ i ∈ rows,after i ⊆ D
  apart : ∀ i ∈ rows,Disjoint circuit (after i)
  before_disjoint : (rows : Set D).PairwiseDisjoint before
  after_disjoint : (rows : Set D).PairwiseDisjoint after
  before_size : ∀ i ∈ rows,(before i).card = 3
  after_size : ∀ i ∈ rows,(after i).card = 3
  marked : ∀ i ∈ rows,i.val ∈ after i
  realizes : ∀ P ⊆ rows, ∃ R ∈ shortestFamily D, ∀ i ∈ rows,
    (∀ x ∈ before i,x ∈ R ↔ i ∉ P) ∧ (∀ x ∈ after i,x ∈ R ↔ i ∈ P)

theorem realize_mask (D C Z K : Finset G) (S A L : D → Finset G) (Y P : Finset D)
    (short : ShortestOddCircuit D C) (zd : Z ⊆ D) (cz : Disjoint C Z)
    (sc : ∀ i ∈ Y,S i ⊆ C) (az : ∀ i ∈ Y,A i ⊆ Z)
    (out : ∀ i ∈ Y,i.val ∉ C ∪ Z) (rep : ∀ i ∈ Y,(∑ x ∈ S i,x) + (∑ a ∈ A i,a) = i.val)
    (tri : (Y : Set D).PairwiseDisjoint (fun i => S i \ K)) (three : ∀ i ∈ Y,(S i \ K).card = 3)
    (labs : (Y : Set D).PairwiseDisjoint L) (two : ∀ i ∈ Y,(L i).card = 2)
    (coord : ∀ i ∈ Y,A i ∩ Y.biUnion L = L i)
    (mask : P ∈ cancelled Y (fun i => S i ∩ K) (fun i => A i \ Y.biUnion L)) :
    swapped C (Function.Embedding.subtype _) (fun i => S i \ K) L P ∈ shortestFamily D := by
  classical
  obtain ⟨pp,c,a⟩ := mem_filter.mp mask
  have py := mem_powerset.mp pp
  let v : (↑D : Type _) ↪ G := Function.Embedding.subtype _
  let T (i : D) := S i \ K
  have tc (i : D) (hi : i ∈ P) : T i ⊆ C := sdiff_subset.trans (sc i (py hi))
  have lz (i : D) (hi : i ∈ P) : L i ⊆ Z := by
    rw [←coord i (py hi)]
    exact inter_subset_left.trans (az i (py hi))
  have oo (i : D) (hi : i ∈ P) : v i ∉ C ∪ Z := out i (py hi)
  have td : (P : Set D).PairwiseDisjoint T := fun _ h _ j ne => tri (py h) (py j) ne
  have ld : (P : Set D).PairwiseDisjoint L := fun _ h _ j ne => labs (py h) (py j) ne
  have size := swap_size C Z v T L P cz tc lz oo td ld (fun i h => three i (py h)) (fun i h => two i (py h))
  have eq := cancelled_sum v S A L K (Y.biUnion L) P (fun i h => coord i (py h)) (fun i h => rep i (py h)) c a
  have zero := swap_sum C Z v T L P cz tc lz oo td ld short.2.2.1 eq
  have sub : swapped C v T L P ⊆ D := by
    apply union_subset (union_subset (sdiff_subset.trans short.1) ((biUnion_subset.mpr lz).trans zd))
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.property
  exact mem_filter.mpr ⟨mem_powerset.mpr sub,sub,size ▸ short.2.1,zero,fun R rd odd rel =>
    size ▸ short.2.2.2 R rd odd rel⟩

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.realize_mask
