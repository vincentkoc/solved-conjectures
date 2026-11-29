import Green51PointedRootSplits

/-! # Extending either side of every split using one common graph -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def graphLift (f : W→V) (B : Finset V) := originRow W B + graphRow f

theorem graphLift_card (f : W→V) (B : Finset V) : (graphLift f B).card=B.card*Fintype.card W := by
  rw [graphLift,graph_sum,pack_card]
  have each (w : W) : (shifted f (fun _ => B) w).card=B.card :=
    card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  simp [each,mul_comm]

theorem graphLift_zero {f : W→V} (at_zero : f 0=0) {B : Finset V} (inc : (0:V)∈B) :
    (0:W×V)∈graphLift f B := by
  rw [graphLift,graph_sum]
  change (0,0)∈_
  rw [pack_mem]
  exact mem_image.mpr ⟨0,inc,by simp [at_zero]⟩

theorem graphLift_square {f : W→V} (good : Complete f) {D : Finset V} (z : 0∈D) (w : W) (a : V) :
    (w,a)∈graphLift f D+graphLift f D ↔ w≠0 ∨ a∈D+D := by
  rw [graphLift,graph_sum]
  simpa only [exists_const] using lift_exact good (fun _ => D) (fun _ => z) w a

theorem lift_split {f : W→V} (good : Complete f) (at_zero : f 0=0)
    {B : Finset V} {u : V} {c d : ℕ} (h : Split B u c d) :
    Split (graphLift f B) (0,u) c (d*Fintype.card W) := by
  obtain ⟨C,D,zc,zd,hc,hd,add,sq⟩ := h
  refine ⟨originRow W C,graphLift f D,by simpa [originRow] using zc,graphLift_zero at_zero zd,
    (origin_card C).trans hc,by rw [graphLift_card,hd],?_,?_⟩
  · unfold graphLift
    rw [←add_assoc,←add]
    simp only [originRow,product_add_product_comm,singleton_add_singleton,zero_add]
  · ext ⟨w,a⟩
    rw [mem_union,origin_square,graphLift_square good zd]
    have prev := Finset.ext_iff.mp sq a
    simp only [mem_union,mem_erase,mem_univ,and_true] at prev
    simp only [mem_erase,mem_univ,and_true,ne_eq,Prod.mk.injEq]
    tauto

theorem lift_both {f : W→V} (good : Complete f) (at_zero : f 0=0)
    {B : Finset V} {u : V} {c d : ℕ} (h : Split B u c d) :
    Split (graphLift f B) (0,u) c (d*Fintype.card W) ∧
      Split (graphLift f B) (0,u) (c*Fintype.card W) d :=
  ⟨lift_split good at_zero h,swap_split (lift_split good at_zero (swap_split h))⟩

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.graphLift
#print axioms Green51NestedRootSizes.graphLift_card
#print axioms Green51NestedRootSizes.graphLift_zero
#print axioms Green51NestedRootSizes.graphLift_square
#print axioms Green51NestedRootSizes.lift_split
#print axioms Green51NestedRootSizes.lift_both
