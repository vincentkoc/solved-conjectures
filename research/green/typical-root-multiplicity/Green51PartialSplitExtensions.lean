import Green51PartialRootLayers

/-! # Splitting one partially lifted row on either side -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green51OneHoleRoots Green51FibreGraphs Green51NestedRootSizes Green51SparseRootExamples
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem tube_split {S : Finset W} {f : W→V} (zs : 0∈S) (zf : f 0=0) (good : CompleteOn S f)
    {B : Finset V} {u : V} {c d : ℕ} (h : Split B u c d) :
    Split (tube S f B) (0,u) c (d*S.card) := by
  obtain ⟨C,D,zc,zd,hc,hd,add,sq⟩ := h
  refine ⟨originRow W C,tube S f D,by simpa [originRow] using zc,tube_zero zs zf zd,
    (origin_card C).trans hc,by rw [tube_card,hd],?_,?_⟩
  · unfold tube
    rw [←add_assoc,←add]
    simp only [originRow,product_add_product_comm,singleton_add_singleton,zero_add]
  · ext ⟨w,v⟩
    rw [mem_union,origin_square,tube_square ⟨0,zs⟩ good zd]
    have old := Finset.ext_iff.mp sq v
    simp only [mem_union,mem_erase,mem_univ,and_true] at old
    simp only [mem_erase,mem_univ,and_true,ne_eq,Prod.mk.injEq]
    tauto

theorem tube_both {S : Finset W} {f : W→V} (zs : 0∈S) (zf : f 0=0) (good : CompleteOn S f)
    {B : Finset V} {u : V} {c d : ℕ} (h : Split B u c d) :
    Split (tube S f B) (0,u) c (d*S.card) ∧ Split (tube S f B) (0,u) (c*S.card) d :=
  ⟨tube_split zs zf good h,swap_split (tube_split zs zf good (swap_split h))⟩

theorem tube_hole {S : Finset W} {f : W→V} (ne : S.Nonempty) (good : CompleteOn S f)
    {B : Finset V} {u : V} (z : 0∈B) (hole : B+B=univ.erase u) :
    tube S f B+tube S f B=univ.erase (0,u) := by
  ext ⟨w,v⟩
  rw [tube_square ne good z,hole]
  simp only [mem_erase,mem_univ,and_true,ne_eq,Prod.mk.injEq]
  tauto

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.tube_split
#print axioms Green51MultiplicativeRootSizes.tube_both
#print axioms Green51MultiplicativeRootSizes.tube_hole
