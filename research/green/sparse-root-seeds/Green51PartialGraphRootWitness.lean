import Green51PartialGraphRowSums
import Green51RankThreeGraphRoots
import Green51DistinctRootOrbits

/-! # Noncanonical roots and recovery of the support of a partially defined graph -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51BoundaryPairs Green51FibreGraphs Green51HyperplaneRoots Green51OneHoleRoots Green51ExceptionalRoots
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem partial_root (S : Finset W) (f : W→V) (sn : S.Nonempty) (good : CompleteOn S f)
    {C : Finset V} (zero : (0:V)∈C) {u : V} (hu : u≠0) (only : C+C=univ.erase u) :
    let B := originRow W C+partialGraph S f
    let A := slab (originRow W C) (partialGraph S f)
    B+B=univ.erase (0,u) ∧ A+A=modified B ∧
      B.card=C.card*S.card ∧ A.card=C.card+S.card := by
  dsimp only
  have hole := partial_row_hole S f sn good zero hu only
  have ne : ((0:W),u)≠0 := fun eq => hu (congrArg Prod.snd eq)
  have cover := (mixed_square_union S f sn good C zero).trans hole
  have root : let A := slab (originRow W C) (partialGraph S f); A+A=modified (originRow W C+partialGraph S f) := by
    dsimp only
    rw [modified_rows _ _ ne hole]
    ext ⟨a,v⟩
    rcases (show ∀ a:ZMod 2, a=0 ∨ a=1 by decide) a with rfl|rfl
    · rw [internal_slice]
      simp only [slab_rows,if_pos rfl,if_neg one_ne_zero]
      simpa [slab,pack_mem] using Finset.ext_iff.mp cover v
    · rw [off_slice]
      simp only [slab_rows,if_pos rfl,if_neg one_ne_zero]
      simp [slab,pack_mem]
  refine ⟨hole,root,?_,?_⟩
  · simpa only [origin_card,partial_card] using (direct_product_card rfl cover hole).symm
  · rw [root_card_sum,slab_rows,slab_rows,if_pos rfl,if_neg one_ne_zero,origin_card,partial_card]


theorem projected_row (S : Finset W) (f : W→V) (C : Finset V) (zc : (0:V)∈C) :
    (originRow W C+partialGraph S f).image Prod.fst=S := by
  ext w
  constructor
  · intro inc
    obtain ⟨⟨x,a⟩,hit,rfl⟩ := mem_image.mp inc
    obtain ⟨⟨p,b⟩,hp,⟨q,c⟩,hq,eq⟩ := mem_add.mp hit
    obtain rfl := mem_singleton.mp (mem_product.mp hp).1
    have qx : q=x := by simpa using congrArg Prod.fst eq
    exact qx ▸ ((mem_partialGraph ..).mp hq).1
  · intro hw
    exact mem_image.mpr ⟨(w,f w),mem_add.mpr ⟨(0,0),mem_product.mpr ⟨mem_singleton_self _,zc⟩,
      (w,f w),(mem_partialGraph ..).mpr ⟨hw,rfl⟩,by simp⟩,rfl⟩

theorem four_irregular (S : Finset W) (f : W→V) (hs : 1 < S.card) (good : CompleteOn S f)
    {C : Finset V} {u : V} (hc : C.card=4) (zero : (0:V)∈C) (nz : u≠0) (only : C+C=univ.erase u) :
    originRow W C + partialGraph S f ∈ irregularRows (W×V) (4*S.card) := by
  classical
  have nz' : ((0:W),u)≠0 := fun eq => nz (congrArg Prod.snd eq)
  obtain ⟨hole,root,size,alt⟩ := partial_root S f (card_pos.mp (by omega)) good zero nz only
  rw [hc] at size alt
  have member := one_hole_mem nz' hole
  rw [size] at member
  apply mem_filter.mpr
  refine ⟨member,_,root,?_⟩
  intro mx
  have sz := (mem_filter.mp mx).2.2
  rw [size,alt] at sz
  omega

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.partial_root
#print axioms Green51SparseRootExamples.projected_row
#print axioms Green51SparseRootExamples.four_irregular
