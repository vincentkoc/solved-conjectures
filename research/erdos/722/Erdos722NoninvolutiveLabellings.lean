import Erdos722DistinctHalfShiftEvents
import Erdos722JointEventCharge
import Erdos722NoninvolutivePeriods

/-! One cyclic labelling avoids every off-diagonal match and every
periodic external block for differences with nonzero double. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section

def AvoidsNoninvolutiveShifts {v N : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v))
    (e : FreePoints U ≃ ZMod N) : Prop :=
  ∀ d : ZMod N,2 • d≠0 → ∀ A∈D,∀ B∈D,¬A⊆U → A∩U=B∩U →
    (freeBlock U A).map (turn e d).toEmbedding≠freeBlock U B

private theorem coordinate_match {v N : ℕ} {U : Finset (Fin v)} (e : FreePoints U ≃ ZMod N)
    (g : Perm (ZMod N)) (d : ZMod N) {A B : Finset (Fin v)}
    (hit : (freeBlock U A).map (turn (e.trans g) d).toEmbedding=freeBlock U B) :
    translateMatch (markedCoordinates e A) (markedCoordinates e B) (turn (Equiv.refl _) d) g := by
  have commute : ((freeBlock U A).map (turn (e.trans g) d).toEmbedding).map (e.trans g).toEmbedding =
      ((markedCoordinates e A).map g.toEmbedding).map (turn (Equiv.refl _) d).toEmbedding := by
    simp only [markedCoordinates,map_map]
    congr 1
    ext x
    simp [turn_apply]
  have eq := congrArg (fun S : Finset (FreePoints U) => S.map (e.trans g).toEmbedding) hit
  exact commute.symm.trans (eq.trans (by rw [markedCoordinates,map_map];rfl))

theorem noninvolutive_free_labelling {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (large : 23≤v-U.card) :
    ∃ e : FreePoints U ≃ ZMod (v-U.card),AvoidsNoninvolutiveShifts D U e := by
  classical
  let N := v-U.card
  let : NeZero N := ⟨by dsimp [N];omega⟩
  let e : FreePoints U ≃ ZMod N := Fintype.equivOfCardEq (by simp [N])
  obtain ⟨H,cap,away⟩ := distinct_half_step_events des U (by omega) e
  let H3 := periodicBlockHits D e 3
  let H4 := periodicBlockHits D e 4
  let H5 := periodicBlockHits D e 5
  let bad := H ∪ ((H3∪H4)∪H5)
  have badNat : bad.card≤H.card+((H3.card+H4.card)+H5.card) :=
    (card_union_le ..).trans (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _)
  have badReal : (bad.card:ℝ)≤(H.card:ℝ)+(((H3.card:ℝ)+(H4.card:ℝ))+(H5.card:ℝ)) := by exact_mod_cast badNat
  have b3 := all_periodic_hits_bound D e (by decide : 0<3)
  have b4 := all_periodic_hits_bound D e (by decide : 0<4)
  have b5 := all_periodic_hits_bound D e (by decide : 0<5)
  have charge := noninvolutive_event_charge des U large
  let distinctCost := (((N/2:ℕ):ℝ)*binomialTraceCost D U 2 5)
  let c (q : ℕ) := ((freeSizeLayer D U q).card:ℝ)*((N:ℝ)/((q:ℝ)*N.choose q))
  have h3 : (H3.card:ℝ)≤c 3*N.factorial := by simpa only [H3,c,mul_assoc] using b3
  have h4 : (H4.card:ℝ)≤c 4*N.factorial := by simpa only [H4,c,mul_assoc] using b4
  have h5 : (H5.card:ℝ)≤c 5*N.factorial := by simpa only [H5,c,mul_assoc] using b5
  have full : distinctCost+c 3+c 4+c 5≤19/20 := charge
  have upper : (bad.card:ℝ)≤(distinctCost+c 3+c 4+c 5)*N.factorial := by
    rw [add_mul,add_mul,add_mul]
    have both := badReal.trans (add_le_add cap (add_le_add (add_le_add h3 h4) h5))
    simpa only [distinctCost,N,add_assoc] using both
  have strict := upper.trans_lt (mul_lt_mul_of_pos_right (full.trans_lt (by norm_num : (19:ℝ)/20<1))
    (show (0:ℝ)<N.factorial by positivity))
  rw [one_mul] at strict
  have small : bad.card<(univ : Finset (Perm (ZMod N))).card := by
    rw [card_univ,Fintype.card_perm,ZMod.card]
    exact_mod_cast strict
  obtain ⟨g,_,clear⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨e.trans g,?_⟩
  intro d nz A hA B hB out tr hit
  have matchg := coordinate_match e g d hit
  by_cases eq : A=B
  · subst B
    exact clear (mem_union_right _ (detect_noninvolutive_block des e nz hA out matchg))
  · have good : g∉H := fun gh => clear (mem_union_left _ gh)
    obtain ⟨i,pos|neg⟩ := halfStep_or_neg (show d≠0 from fun h => nz (by simp [h]))
    · exact away _ good i A hA B hB eq tr (pos.symm ▸ matchg)
    · have rev := reverse_turn_match (Equiv.refl (ZMod N)) d matchg
      exact away _ good i B hB A hA (Ne.symm eq) tr.symm (neg.symm ▸ rev)

#print axioms AvoidsNoninvolutiveShifts
#print axioms noninvolutive_free_labelling
end
end Erdos722.CyclicPacking
