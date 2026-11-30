import Erdos722NoninvolutiveLabellings
import Erdos722ExactFreeCycles

/-! One labelling works simultaneously for every set of exponents with distinct doubles. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section
variable {v N : ℕ} {D : DesignFamily v} {U : Finset (Fin v)}

def ExactOnPowers (D : DesignFamily v) (U : Finset (Fin v)) (e : FreePoints U ≃ ZMod N)
    (S : Set (ZMod N)) : Prop :=
  S.InjOn (copyAt D U e) ∧ ∀ a∈S,∀ b∈S,a≠b → copyAt D U e a ∩ copyAt D U e b=inside D U

private theorem common_block_noninvolutive {e : FreePoints U ≃ ZMod N} (avoid : AvoidsNoninvolutiveShifts D U e)
    {a b : ZMod N} (ne : (2:ℕ) • a≠2 • b) {A B : Finset (Fin v)} (hA : A∈D) (hB : B∈D)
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
  exact avoid _ (by rwa [smul_sub,sub_ne_zero]) _ hA _ hB outside trace free

theorem copies_with_distinct_doubles {e : FreePoints U ≃ ZMod N} (avoid : AvoidsNoninvolutiveShifts D U e)
    (external : ∃ A∈D,¬A⊆U) {a b : ZMod N} (ne : (2:ℕ) • a≠2 • b) :
    copyAt D U e a≠copyAt D U e b ∧ copyAt D U e a ∩ copyAt D U e b=inside D U := by
  have fixed (A : Finset (Fin v)) (sub : A⊆U) (a : ZMod N) :
      A.map (pointTurn U e a).toEmbedding=A := by
    rw [map_eq_image]
    exact (image_congr (g:=id) fun x hx => pointTurn_fixed U e a (sub hx)).trans image_id
  constructor
  · intro same
    obtain ⟨A,hA,out⟩ := external
    have member : A.map (pointTurn U e a).toEmbedding∈copyAt D U e a := mem_map.mpr ⟨A,hA,rfl⟩
    rw [same] at member
    obtain ⟨B,hB,eq⟩ := mem_map.mp member
    exact out (common_block_noninvolutive avoid ne hA hB eq.symm)
  · ext C
    constructor
    · intro hC
      obtain ⟨A,hA,eqA⟩ := mem_map.mp (mem_inter.mp hC).1
      obtain ⟨B,hB,eqB⟩ := mem_map.mp (mem_inter.mp hC).2
      have sub := common_block_noninvolutive avoid ne hA hB (eqA.trans eqB.symm)
      exact (eqA.symm.trans (fixed A sub a)) ▸ mem_filter.mpr ⟨hA,sub⟩
    · intro hC
      obtain ⟨hd,sub⟩ := mem_filter.mp hC
      exact mem_inter.mpr ⟨mem_map.mpr ⟨C,hd,fixed C sub a⟩,mem_map.mpr ⟨C,hd,fixed C sub b⟩⟩

theorem one_labelling_for_distinct_doubles (des : D.IsBlockDesign 2 5) (U : Finset (Fin v))
    (count : v-U.card=N) (large : 23≤N) :
    ∃ e : FreePoints U ≃ ZMod N,∀ S : Set (ZMod N),S.InjOn (fun a => (2:ℕ) • a) → ExactOnPowers D U e S := by
  subst N
  obtain ⟨e,avoid⟩ := noninvolutive_free_labelling des U large
  have external : ∃ A∈D,¬A⊆U := by
    have room : 2≤(univ \ U).card := by
      rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin]
      omega
    obtain ⟨T,sub,size⟩ := exists_subset_card_eq room
    obtain ⟨B,⟨mem,inc⟩,_⟩ := des.2 T size
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
    exact ⟨B,mem,fun h => (mem_sdiff.mp (sub hx)).2 (h (inc hx))⟩
  refine ⟨e,fun S inj => ⟨?_,?_⟩⟩
  · intro a ha b hb eq
    by_contra ne
    exact (copies_with_distinct_doubles avoid external (fun h => ne (inj ha hb h))).1 eq
  · intro a ha b hb ne
    exact (copies_with_distinct_doubles avoid external (fun h => ne (inj ha hb h))).2

#print axioms ExactOnPowers
#print axioms copies_with_distinct_doubles
#print axioms one_labelling_for_distinct_doubles
end
end Erdos722.CyclicPacking
