import Erdos722OddFreeLabellings
import Erdos722MarkedCyclicOrbits

/-! A cyclic orbit with exact common blocks between every two different
powers, including powers whose orders divide some free-block sizes. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section
variable {v N : ℕ} {D : DesignFamily v} {U : Finset (Fin v)}

def ExactFreeCycle (D : DesignFamily v) (U : Finset (Fin v)) (N : ℕ) : Prop :=
  ∃ e : FreePoints U ≃ ZMod N, Function.Injective (copyAt D U e) ∧
    ∀ a b : ZMod N,a≠b → copyAt D U e a ∩ copyAt D U e b = inside D U

private theorem common_block_is_fixed {e : FreePoints U ≃ ZMod N} (avoid : AvoidsAllShifts D U e)
    {a b : ZMod N} (ne : a≠b) {A B : Finset (Fin v)} (hA : A∈D) (hB : B∈D)
    (same : A.map (pointTurn U e a).toEmbedding=B.map (pointTurn U e b).toEmbedding) : A⊆U := by
  have undo : A.map (pointTurn U e (a-b)).toEmbedding=B := by
    apply map_injective (pointTurn U e b).toEmbedding
    rw [map_map]
    convert same using 2
    apply Function.Embedding.ext
    intro x
    change (pointTurn U e b*pointTurn U e (a-b)) x=pointTurn U e a x
    rw [pointTurn,pointTurn,←map_mul,turn_mul,add_comm b,sub_add_cancel];rfl
  obtain ⟨trace,free⟩ := trace_of_hit (turn e (a-b)) undo
  by_contra outside
  exact avoid _ (sub_ne_zero.mpr ne) _ hA _ hB outside trace free

theorem exact_cycle_of_avoidance {e : FreePoints U ≃ ZMod N} (avoid : AvoidsAllShifts D U e)
    (external : ∃ A∈D,¬A⊆U) : ExactFreeCycle D U N := by
  have fixed (A : Finset (Fin v)) (sub : A⊆U) (a : ZMod N) :
      A.map (pointTurn U e a).toEmbedding=A := by
    rw [map_eq_image]
    exact (image_congr (g:=id) fun x hx => pointTurn_fixed U e a (sub hx)).trans image_id
  refine ⟨e,?_,?_⟩
  · intro a b same
    by_contra ne
    obtain ⟨A,hA,out⟩ := external
    have member : A.map (pointTurn U e a).toEmbedding∈copyAt D U e a := mem_map.mpr ⟨A,hA,rfl⟩
    rw [same] at member
    obtain ⟨B,hB,eq⟩ := mem_map.mp member
    exact out (common_block_is_fixed avoid ne hA hB eq.symm)
  · intro a b ne
    ext C
    constructor
    · intro hC
      obtain ⟨A,hA,eqA⟩ := mem_map.mp (mem_inter.mp hC).1
      obtain ⟨B,hB,eqB⟩ := mem_map.mp (mem_inter.mp hC).2
      have sub := common_block_is_fixed avoid ne hA hB (eqA.trans eqB.symm)
      exact (eqA.symm.trans (fixed A sub a)) ▸ mem_filter.mpr ⟨hA,sub⟩
    · intro hC
      obtain ⟨hd,sub⟩ := mem_filter.mp hC
      exact mem_inter.mpr ⟨mem_map.mpr ⟨C,hd,fixed C sub a⟩,mem_map.mpr ⟨C,hd,fixed C sub b⟩⟩

theorem odd_exact_free_cycle (des : D.IsBlockDesign 2 5) (U : Finset (Fin v))
    (large : 60≤v-U.card) (odd : Odd (v-U.card)) : ExactFreeCycle D U (v-U.card) := by
  obtain ⟨e,avoid⟩ := odd_free_labelling des U large odd
  apply exact_cycle_of_avoidance avoid
  have room : 2≤(univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq room
  obtain ⟨B,⟨mem,inc⟩,_⟩ := des.2 T size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
  exact ⟨B,mem,fun h => (mem_sdiff.mp (sub hx)).2 (h (inc hx))⟩

#print axioms ExactFreeCycle
#print axioms exact_cycle_of_avoidance
#print axioms odd_exact_free_cycle
end
end Erdos722.CyclicPacking
