import Green51ClippedCircuitRows
import Green51TwoBitExpansion

/-! # Reading the disjoint portions of a traded circuit -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51CircuitTrades

variable {I G : Type*} [DecidableEq I] [DecidableEq G]

def swapped (C : Finset G) (v : I ↪ G) (T L : I → Finset G) (P : Finset I) :=
  ((C\P.biUnion T)∪P.biUnion L)∪P.map v

private theorem parts (C Z : Finset G) (v : I ↪ G) (T L : I → Finset G) (P : Finset I)
    (cz : Disjoint C Z) (lz : ∀ i∈P,L i⊆Z) (out : ∀ i∈P,v i∉C∪Z) :
    Disjoint (C\P.biUnion T) (P.biUnion L) ∧ Disjoint ((C\P.biUnion T)∪P.biUnion L) (P.map v) := by
  have lab : P.biUnion L⊆Z := biUnion_subset.mpr lz
  refine ⟨cz.mono sdiff_subset lab,disjoint_left.mpr ?_⟩
  intro x h hp
  obtain ⟨i,ip,rfl⟩ := mem_map.mp hp
  exact out i ip ((union_subset_union sdiff_subset lab) h)

theorem swap_size (C Z : Finset G) (v : I ↪ G) (T L : I → Finset G) (P : Finset I)
    (cz : Disjoint C Z) (tc : ∀ i∈P,T i⊆C) (lz : ∀ i∈P,L i⊆Z) (out : ∀ i∈P,v i∉C∪Z)
    (tri : (P : Set I).PairwiseDisjoint T) (labs : (P : Set I).PairwiseDisjoint L)
    (three : ∀ i∈P,(T i).card=3) (two : ∀ i∈P,(L i).card=2) : (swapped C v T L P).card=C.card := by
  obtain ⟨a,b⟩ := parts C Z v T L P cz lz out
  have cut := card_sdiff_add_card_eq_card (biUnion_subset.mpr tc)
  rw [swapped,card_union_of_disjoint b,card_union_of_disjoint a,card_map]
  rw [card_biUnion tri,sum_congr rfl three] at cut
  rw [card_biUnion labs,sum_congr rfl two]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at *
  omega

theorem swap_marker (C Z : Finset G) (v : I ↪ G) (T L : I → Finset G) (P : Finset I) (i : I)
    (out : v i∉C∪Z) (lz : ∀ j∈P,L j⊆Z) : v i∈swapped C v T L P ↔ i∈P := by
  have lab := biUnion_subset.mpr lz
  constructor
  · intro h
    rcases mem_union.mp h with inside|mark
    · exact False.elim (out ((union_subset_union sdiff_subset lab) inside))
    · obtain ⟨j,jp,eq⟩ := mem_map.mp mark
      exact v.injective eq ▸ jp
  · intro ip
    exact mem_union_right _ (mem_map.mpr ⟨i,ip,rfl⟩)

theorem swap_sum [AddCommGroup G] [Module F G] (C Z : Finset G) (v : I ↪ G) (T L : I → Finset G) (P : Finset I)
    (cz : Disjoint C Z) (tc : ∀ i∈P,T i⊆C) (lz : ∀ i∈P,L i⊆Z) (out : ∀ i∈P,v i∉C∪Z)
    (tri : (P : Set I).PairwiseDisjoint T) (labs : (P : Set I).PairwiseDisjoint L)
    (zero : (∑ x∈C,x)=0) (eq : (∑ i∈P,v i)=(∑ i∈P,∑ x∈T i,x)+(∑ i∈P,∑ x∈L i,x)) :
    (∑ x∈swapped C v T L P,x)=0 := by
  obtain ⟨a,b⟩ := parts C Z v T L P cz lz out
  have cut := sum_sdiff (biUnion_subset.mpr tc) (f:=id)
  simp only [id_eq,sum_biUnion tri,zero] at cut
  rw [swapped,sum_union b,sum_union a,sum_map,sum_biUnion labs]
  try simp only [Function.comp_def]
  rw [eq]
  calc _ = ((∑ x∈C\P.biUnion T,x)+(∑ i∈P,∑ x∈T i,x))+
            ((∑ i∈P,∑ x∈L i,x)+(∑ i∈P,∑ x∈L i,x)) := by abel
       _ = 0 := by rw [ZModModule.add_self,add_zero];exact cut

end Green51CircuitTrades

#print axioms Green51CircuitTrades.swap_size
#print axioms Green51CircuitTrades.swap_marker
#print axioms Green51CircuitTrades.swap_sum
