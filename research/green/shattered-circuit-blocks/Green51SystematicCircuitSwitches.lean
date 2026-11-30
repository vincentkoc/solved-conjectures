import Green51CircuitSwitchWitnesses
import Green51DisjointCoordinatePairs
import Green51CircuitPresentationSeparation

/-! # Systematic block coordinates on the family of minimum odd circuits -/

open scoped Pointwise

open Finset Green51CircuitTrades Green53ParityThreshold Green51GirthFrame
open scoped BigOperators Classical
namespace Green51CircuitSwitches

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

theorem build_switches (D C Z K : Finset G) (S A L : D → Finset G) (Y : Finset D)
    (short : ShortestOddCircuit D C) (zd : Z ⊆ D) (cz : Disjoint C Z)
    (sc : ∀ i ∈ Y,S i ⊆ C) (az : ∀ i ∈ Y,A i ⊆ Z)
    (out : ∀ i ∈ Y,i.val ∉ C ∪ Z) (rep : ∀ i ∈ Y,(∑ x ∈ S i,x) + (∑ a ∈ A i,a) = i.val)
    (tri : (Y : Set D).PairwiseDisjoint (fun i => S i \ K)) (three : ∀ i ∈ Y,(S i \ K).card = 3)
    (labs : (Y : Set D).PairwiseDisjoint L) (two : ∀ i ∈ Y,(L i).card = 2)
    (coord : ∀ i ∈ Y,A i ∩ Y.biUnion L = L i) :
    ∃ w : SwitchWitness D,w.circuit = C ∧ Y.card ≤ w.rows.card + K.card + (Z \ Y.biUnion L).card := by
  classical
  let T (i : D) := S i \ K
  let v : (↑D : Type _) ↪ G := Function.Embedding.subtype _
  let U := otherTriple v L
  have lz (i : D) (hi : i ∈ Y) : L i ⊆ Z := by
    rw [←coord i hi];exact inter_subset_left.trans (az i hi)
  have rout (i : D) (hi : i ∈ Y) : v i ∉ Z := fun h => out i hi (mem_union_right _ h)
  have apart (i : D) (hi : i ∈ Y) : Disjoint C (U i) := other_triple_disjoint C Z v L i cz (lz i hi) (out i hi)
  have us := other_triples_pairwise Y Z v L lz rout labs
  have ts (i : D) (hi : i ∈ Y) : T i ⊆ C := sdiff_subset.trans (sc i hi)
  obtain ⟨B,by',sz,choices⟩ := systematic_masks Y K (Z \ Y.biUnion L) (fun i => S i ∩ K)
    (fun i => A i \ Y.biUnion L) (fun _ _ => inter_subset_right)
    (fun i hi x hx => mem_sdiff.mpr ⟨az i hi (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
  let E := Y \ B
  have ey : E ⊆ Y := sdiff_subset
  have total : E.card + B.card = Y.card := card_sdiff_add_card_eq_card by'
  have ar (i : D) (hi : i ∈ E) : (U i).card = 3 := by
    change (insert (v i) (L i)).card = 3
    rw [card_insert_of_notMem (fun h => rout i (ey hi) (lz i (ey hi) h)),two i (ey hi)]
  let w : SwitchWitness D := {
    circuit := C
    shortest := short
    rows := E
    before := T
    after := U
    before_sub := fun i hi => ts i (ey hi)
    after_sub := fun i hi => insert_subset i.property ((lz i (ey hi)).trans zd)
    apart := fun i hi => apart i (ey hi)
    before_disjoint := fun _ h _ j ne => tri (ey h) (ey j) ne
    after_disjoint := fun _ h _ j ne => us (ey h) (ey j) ne
    before_size := fun i hi => three i (ey hi)
    after_size := ar
    marked := fun i _ => mem_insert_self _ _
    realizes := by
      intro P pe
      obtain ⟨Q,mask,proj⟩ := choices P pe
      have qy : Q ⊆ Y := mem_powerset.mp (mem_filter.mp mask).1
      refine ⟨swapped C v T L Q,realize_mask D C Z K S A L Y Q short zd cz sc az out rep
        tri three labs two coord mask,?_⟩
      intro i hi
      have read := switched_trace Y Q C T U qy ts apart tri us i (ey hi)
      have equivalent : i ∈ Q ↔ i ∈ P := by rw [←proj];simp [(mem_sdiff.mp hi).2]
      rw [swapped_union]
      simpa only [equivalent] using read }
  exact ⟨w,rfl,by change Y.card ≤ E.card + K.card + _;omega⟩

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.build_switches
