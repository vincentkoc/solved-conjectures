import Green51OneHoleGraphFibres
import Green51MaximumRootSize

/-! # Canonical and graph roots of the same one-hole binary sumset -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51FibreGraphs Green51HyperplaneRoots
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem alternative_square (f : W → V) (good : Complete f) (C : Finset V) (zero : (0:V)∈C) :
    let P := originRow W C
    let D := graphRow f
    (P+P)∪(D+D)=(P+D)+(P+D) := by
  dsimp only
  ext ⟨w,v⟩
  rw [mem_union,graph_square f good,origin_square,graph_sum]
  have z : (0:V)∈C+C := by simpa only [zero_add] using add_mem_add zero zero
  have rhs := lift_exact good (fun _ => C) (fun _ => zero) w v
  dsimp only at rhs
  rw [rhs]
  simp only [exists_const]
  by_cases hw : w=0 <;> by_cases hv : v=0 <;> simp_all

theorem lifted_hole (f : W → V) (good : Complete f) {C : Finset V} (zero : (0:V)∈C)
    {u : V} (only : C+C=univ.erase u) :
    let B := originRow W C+graphRow f
    B+B=univ.erase (0,u) := by
  dsimp only
  ext ⟨w,v⟩
  have hit := lift_exact good (fun _ => C) (fun _ => zero) w v
  dsimp only at hit
  rw [graph_sum,hit,only]
  simp only [exists_const,mem_erase,mem_univ,and_true,Prod.mk.injEq]
  by_cases h : w=0 <;> simp [h,Prod.ext_iff]

theorem graph_alternative (f : W → V) (good : Complete f) {C : Finset V} (zero : (0:V)∈C)
    {u : V} (hu : u≠0) (only : C+C=univ.erase u) :
    let B := originRow W C+graphRow f
    let A := slab (originRow W C) (graphRow f)
    B+B=univ.erase (0,u) ∧ A+A=modified B ∧
      B.card=C.card*Fintype.card W ∧ A.card=C.card+Fintype.card W := by
  dsimp only
  have hole := lifted_hole f good zero only
  have ne : ((0:W),u)≠0 := fun eq => hu (congrArg Prod.snd eq)
  have cover := (alternative_square f good C zero).trans hole
  have root : let A := slab (originRow W C) (graphRow f); A+A=modified (originRow W C+graphRow f) := by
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
  · simpa only [origin_card,graph_card] using (direct_product_card rfl cover hole).symm
  · rw [root_card_sum,slab_rows,slab_rows,if_pos rfl,if_neg one_ne_zero,origin_card,graph_card]

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.alternative_square
#print axioms Green51OneHoleRoots.lifted_hole
#print axioms Green51OneHoleRoots.graph_alternative
