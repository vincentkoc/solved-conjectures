import Erdos722NineGridTestBlocks

/-! Counting scalar graphs as distinct blocks in an injective affine grid. -/
namespace Erdos722.ScalarGraphTests
open Finset OnePoint TransversalGrids
open scoped Classical
variable {S K : Type*} [Fintype S]
variable (g : S → S → K) (inj : Function.Injective (fun p : S×S ↦ g p.1 p.2))

noncomputable def graphBlock (T : S → S) := pathBlock fun i ↦ g i (T i)

include inj in
theorem graph_coordinates (T : S → S) (i j : S) :
    (↑(g i j) : OnePoint K)∈graphBlock g T ↔ j=T i := by
  rw [graphBlock,path_affine_mem]
  constructor
  · rintro ⟨k,hk⟩
    have eq := inj (a₁:=(k,T k)) (a₂:=(i,j)) hk
    obtain rfl := congrArg Prod.fst eq
    exact (congrArg Prod.snd eq).symm
  · rintro rfl
    exact Set.mem_range_self i

include inj in
theorem graphBlock_injective : Function.Injective (graphBlock g) := by
  intro T U eq
  funext i
  exact (graph_coordinates g inj U i _).mp (eq ▸ (graph_coordinates g inj T i _).mpr rfl)

variable [Field S]

include inj in
theorem graph_outside (T : S → S) (varies : T 0≠T 1) (off : ∃ i,T i≠i) :
    graphBlock g T∉gridBlocks g := by
  intro h
  have on (i : S) := (graph_coordinates g inj T i _).mpr rfl
  rcases (grid_membership g).mp h with eq|⟨j,eq⟩|⟨j,eq⟩
  · obtain ⟨i,ne⟩ := off
    exact ne (((incidence_coordinates g inj i _).2.2.mp (eq ▸ on i)).symm)
  · have row (i : S) := ((incidence_coordinates g inj i _).1 j).mp (eq ▸ on i)
    exact varies ((row 0).trans (row 1).symm)
  · have col (i : S) := ((incidence_coordinates g inj i _).2.1 j).mp (eq ▸ on i)
    exact zero_ne_one ((col 0).trans (col 1).symm)

noncomputable def graphTests (a : S) := insert (graphBlock g fun i ↦ i+1)
  (insert (graphBlock g fun i ↦ a*i) (gridBlocks g))

include inj in
theorem graph_test_count (a : S) (ha : a≠0) (ha' : a≠1) :
    (graphTests g a).card=2*Fintype.card S+3 := by
  classical
  have slope := graph_outside g inj (fun i ↦ a*i) (by simpa using ha.symm) ⟨1,by simpa using ha'⟩
  have shift := graph_outside g inj (fun i ↦ i+1) (by simp) ⟨0,by simp⟩
  have diff : graphBlock g (fun i ↦ i+1)≠graphBlock g (fun i ↦ a*i) := by
    intro eq
    have bad := congrFun (graphBlock_injective g inj eq) 0
    simp at bad
  rw [graphTests,card_insert_of_notMem (by simpa only [mem_insert,not_or] using And.intro diff shift),
    card_insert_of_notMem slope,grid_block_count g inj]

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.graphBlock
#print axioms Erdos722.ScalarGraphTests.graph_coordinates
#print axioms Erdos722.ScalarGraphTests.graphBlock_injective
#print axioms Erdos722.ScalarGraphTests.graph_outside
#print axioms Erdos722.ScalarGraphTests.graphTests
#print axioms Erdos722.ScalarGraphTests.graph_test_count
