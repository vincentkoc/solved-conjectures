import Erdos722GridPathBlocks

/-! Count the actual source blocks rather than recording parametrized
tests with possible repetitions. -/
namespace Erdos722.TransversalGrids
open Set Finset OnePoint
open scoped Classical
variable {S K : Type*} [Fintype S] [Zero S] [One S] [NeZero (1:S)]
variable (g : S → S → K)

noncomputable def rowBlock (j : S) := pathBlock fun i ↦ g i j
noncomputable def colBlock (i : S) := pathBlock (g i)
noncomputable def diagonalBlock := pathBlock fun i ↦ g i i
noncomputable def gridBlocks := insert (diagonalBlock g) ((Finset.univ.image (rowBlock g))∪(Finset.univ.image (colBlock g)))

omit [Zero S] [One S] [NeZero (1:S)] in
theorem grid_membership {B : Finset (OnePoint K)} :
    B∈gridBlocks g ↔ B=diagonalBlock g ∨ (∃ j,B=rowBlock g j) ∨ ∃ i,B=colBlock g i := by
  simp [gridBlocks,eq_comm]

variable (inj : Function.Injective (fun p : S×S ↦ g p.1 p.2))

omit [Zero S] [One S] [NeZero (1:S)] in
include inj in
theorem incidence_coordinates (i j : S) :
    (∀ k,(↑(g i j) : OnePoint K)∈rowBlock g k ↔ j=k) ∧
    (∀ k,(↑(g i j) : OnePoint K)∈colBlock g k ↔ i=k) ∧
    ((↑(g i j) : OnePoint K)∈diagonalBlock g ↔ i=j) := by
  refine ⟨fun k ↦ ?_,fun k ↦ ?_,?_⟩
  · rw [rowBlock,path_affine_mem]
    exact ⟨fun ⟨l,hl⟩ ↦ (congrArg Prod.snd (inj (a₁:=(l,k)) (a₂:=(i,j)) hl)).symm,fun eq ↦ eq ▸ mem_range_self i⟩
  · rw [colBlock,path_affine_mem]
    exact ⟨fun ⟨l,hl⟩ ↦ (congrArg Prod.fst (inj (a₁:=(k,l)) (a₂:=(i,j)) hl)).symm,fun eq ↦ eq ▸ mem_range_self j⟩
  · rw [diagonalBlock,path_affine_mem]
    constructor
    · rintro ⟨l,hl⟩
      have eq := inj (a₁:=(l,l)) (a₂:=(i,j)) hl
      exact (congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq)
    · rintro rfl
      exact mem_range_self i

include inj in
theorem grid_block_count : (gridBlocks g).card=2*Fintype.card S+1 := by
  classical
  have rowInj : Function.Injective (rowBlock g) := by
    intro j k eq
    exact ((incidence_coordinates g inj 0 j).1 k).mp (eq ▸ ((incidence_coordinates g inj 0 j).1 j).mpr rfl)
  have colInj : Function.Injective (colBlock g) := by
    intro i k eq
    exact ((incidence_coordinates g inj i 0).2.1 k).mp (eq ▸ ((incidence_coordinates g inj i 0).2.1 i).mpr rfl)
  have other (i : S) : ∃ j : S,j≠i := by
    by_cases z : i=0
    · exact ⟨1,z ▸ NeZero.ne _⟩
    · exact ⟨0,Ne.symm z⟩
  have dis : Disjoint (Finset.univ.image (rowBlock g)) (Finset.univ.image (colBlock g)) := by
    apply Finset.disjoint_left.mpr
    rintro B hB hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    obtain ⟨i,_,eq⟩ := mem_image.mp hc
    obtain ⟨l,li⟩ := other i
    have both := incidence_coordinates g inj l j
    exact li ((both.2.1 i).mp (eq ▸ (both.1 j).mpr rfl))
  have outside : diagonalBlock g∉Finset.univ.image (rowBlock g) ∪ Finset.univ.image (colBlock g) := by
    intro h
    rcases mem_union.mp h with hr|hc
    · obtain ⟨j,_,eq⟩ := mem_image.mp hr
      obtain ⟨i,ne⟩ := other j
      have both := incidence_coordinates g inj i i
      exact ne ((both.1 j).mp (eq ▸ both.2.2.mpr rfl))
    · obtain ⟨j,_,eq⟩ := mem_image.mp hc
      obtain ⟨i,ne⟩ := other j
      have both := incidence_coordinates g inj i i
      exact ne ((both.2.1 j).mp (eq ▸ both.2.2.mpr rfl))
  rw [gridBlocks,card_insert_of_notMem outside,card_union_of_disjoint dis,card_image_of_injective _ rowInj,
    card_image_of_injective _ colInj,card_univ]
  omega

#print axioms rowBlock
#print axioms colBlock
#print axioms diagonalBlock
#print axioms gridBlocks
#print axioms grid_membership
#print axioms incidence_coordinates
#print axioms grid_block_count
end Erdos722.TransversalGrids
