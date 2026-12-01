import Erdos722GridCommonPencilTests

/-! A pair of nine-test charts can be arranged to share exactly three
specified blocks. Fifteen is the smallest union size in this scheme. -/
namespace Erdos722.TransversalGrids
open Finset Matrix OnePoint SublinePencils ErasedDirections
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

theorem grid_intersection_le (a b : GL (Fin 2) K) (poles : a • (∞ : OnePoint K)≠b • ∞)
    (o u v x y z : K) (first : Function.Bijective (point E o u v)) (second : Function.Injective (point E x y z)) :
    (gridAt E a o u v ∩ gridAt E b x y z).card≤3 :=
  (card_le_card (inter_subset_inter (fun _ h ↦ h) (chart_grid_in_pencil E b x y z second))).trans
    (shared_grid_bound E a o u v first _ poles)

theorem grid_union_lower (se : Fintype.card E=4) (a b : GL (Fin 2) K) (poles : a • (∞ : OnePoint K)≠b • ∞)
    (o u v x y z : K) (first : Function.Bijective (point E o u v)) (second : Function.Injective (point E x y z)) :
    15≤(gridAt E a o u v ∪ gridAt E b x y z).card := by
  have upper := grid_intersection_le E a b poles o u v x y z first second
  have total := card_union_add_card_inter (gridAt E a o u v) (gridAt E b x y z)
  rw [moved_grid_size E a o u v first.1,moved_grid_size E b x y z second,se] at total
  omega

theorem prescribed_fifteen (sk : Fintype.card K=16) (se : Fintype.card E=4)
    (a b : GL (Fin 2) K) (poles : a • (∞ : OnePoint K)≠b • ∞) (T : Finset (Finset (OnePoint K)))
    (hT : T.card=3) (inside : T⊆poleBlocks E (a • ∞) ∩ poleBlocks E (b • ∞)) :
    ∃ o u v x y z : K,Function.Bijective (point E o u v) ∧ Function.Bijective (point E x y z) ∧
      gridAt E a o u v ∩ gridAt E b x y z=T ∧ (gridAt E a o u v ∪ gridAt E b x y z).card=15 := by
  have sq : Fintype.card K=Fintype.card E*Fintype.card E := by rw [sk,se]
  obtain ⟨o,u,v,ba,sub⟩ := three_in_chart E sq a _ poles T hT inside
  obtain ⟨x,y,z,bb,sub'⟩ := three_in_chart E sq b _ poles.symm T hT (by rwa [inter_comm])
  have meets : T⊆gridAt E a o u v ∩ gridAt E b x y z := subset_inter sub sub'
  have equal := eq_of_subset_of_card_le meets ((grid_intersection_le E a b poles o u v x y z ba bb.1).trans_eq hT.symm)
  have total := card_union_add_card_inter (gridAt E a o u v) (gridAt E b x y z)
  rw [←equal,hT,moved_grid_size E a o u v ba.1,moved_grid_size E b x y z bb.1,se] at total
  exact ⟨o,u,v,x,y,z,ba,bb,equal.symm,by omega⟩

theorem choose_three_shared (sk : Fintype.card K=16) (se : Nat.card E=4) (t s : OnePoint K) (ne : t≠s) :
    ∃ T⊆poleBlocks E t ∩ poleBlocks E s,T.card=3 := by
  have count := common_pencil_count E t s ne
  rw [sk,se] at count
  apply exists_subset_card_eq
  change (poleBlocks E t ∩ poleBlocks E s).card*3=15 at count
  omega

#print axioms grid_intersection_le
#print axioms grid_union_lower
#print axioms prescribed_fifteen
#print axioms choose_three_shared
end Erdos722.TransversalGrids
