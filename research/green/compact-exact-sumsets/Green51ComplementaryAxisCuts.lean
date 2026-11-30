import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Deleting forbidden coordinates from complementary axes -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators
namespace Green51ExactMasks
variable {V K : Type*} [AddCommGroup V] [AddCommGroup K] [Fintype V] [Fintype K]
  [DecidableEq V] [DecidableEq K]

def Coordinates (f : Fin 3 → V →+ K) : Prop :=
  ∀ i j,i ≠ j → Function.Bijective (fun x => (f i x,f j x))

def axis (f : Fin 3 → V →+ K) (i : Fin 3) : Finset V :=
  univ.filter fun x => f i x = 0

def cut (f : Fin 3 → V →+ K) (D : Finset V) (i : Fin 3) : Finset V :=
  (univ.erase i).biUnion fun j => (axis f i).filter fun x => f j x ∈ D.image (f j)

def pruned (f : Fin 3 → V →+ K) (D : Finset V) : Finset V :=
  univ.biUnion fun i => axis f i \ cut f D i

theorem axis_injective {f : Fin 3 → V →+ K} (coords : Coordinates f) {i j : Fin 3} (ij : i ≠ j) :
    Set.InjOn (f j) (axis f i : Set V) := by
  intro x hx y hy eq
  have xz := (mem_filter.mp hx).2
  have yz := (mem_filter.mp hy).2
  exact (coords i j ij).injective (Prod.ext (xz.trans yz.symm) eq)

theorem axis_bound {f : Fin 3 → V →+ K} (coords : Coordinates f) (i : Fin 3) :
    (axis f i).card ≤ Fintype.card K := by
  obtain ⟨j,ne⟩ := exists_ne i
  simpa using card_le_card_of_injOn (f j) (t := univ) (fun _ _ => mem_univ _) (axis_injective coords ne.symm)

theorem cut_bound {f : Fin 3 → V →+ K} (coords : Coordinates f) (D : Finset V) (i : Fin 3) :
    (cut f D i).card ≤ 2 * D.card := by
  have one (j : Fin 3) (ne : j ∈ univ.erase i) :
      ((axis f i).filter fun x => f j x ∈ D.image (f j)).card ≤ D.card := by
    apply (card_le_card_of_injOn (f j) (t := D.image (f j)) (fun _ h => (mem_filter.mp h).2)
      (fun x hx y hy eq => axis_injective coords (mem_erase.mp ne).1.symm (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq)).trans
    exact card_image_le
  calc (cut f D i).card ≤ ∑ j ∈ univ.erase i,((axis f i).filter fun x => f j x ∈ D.image (f j)).card := card_biUnion_le
       _ ≤ ∑ _j ∈ univ.erase i,D.card := sum_le_sum one
       _ = 2 * D.card := by simp [card_erase_of_mem]

theorem pruned_avoids {f : Fin 3 → V →+ K} (D : Finset V)
    (miss : ∀ i d,d ∈ D → f i d ≠ 0) : Disjoint (pruned f D + pruned f D) D := by
  apply disjoint_left.mpr
  intro z hz hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
  obtain ⟨j,_,hb⟩ := mem_biUnion.mp hb
  obtain ⟨ax,ac⟩ := mem_sdiff.mp ha
  have bz := (mem_filter.mp (mem_sdiff.mp hb).1).2
  change f j b = 0 at bz
  by_cases eq : i = j
  · subst j
    exact miss i _ hd (by rw [map_add,(mem_filter.mp ax).2,bz,add_zero])
  · apply ac (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩,mem_filter.mpr ⟨ax,?_⟩⟩)
    exact mem_image.mpr ⟨a+b,hd,by simp [bz]⟩

end Green51ExactMasks

#print axioms Green51ExactMasks.axis_injective
#print axioms Green51ExactMasks.axis_bound
#print axioms Green51ExactMasks.cut_bound
#print axioms Green51ExactMasks.pruned_avoids
