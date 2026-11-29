import Erdos722PeriodicLabellingMass
import Erdos722FreePairResources
import Erdos722CyclicMatchProbability

/-! The cost of all possible self-matches is charged once per free
block, even when more than one translation fixes that block. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking BlockRefinements
open scoped Classical
noncomputable section
variable {v N : ℕ} [NeZero N] {U : Finset (Fin v)}

def markedCoordinates (e : FreePoints U ≃ ZMod N) (B : Finset (Fin v)) :=
  (freeBlock U B).map e.toEmbedding

omit [NeZero N] in
theorem marked_coordinates_card (e : FreePoints U ≃ ZMod N) (B : Finset (Fin v)) :
    (markedCoordinates e B).card=(B \ U).card := by
  rw [markedCoordinates,card_map,freeBlock_card]
  have eq := card_sdiff_add_card_inter B U
  omega

def periodicBlockHits (D : Finset (Finset (Fin v))) (e : FreePoints U ≃ ZMod N) (q : ℕ) :
    Finset (Perm (ZMod N)) :=
  (freeSizeLayer D U q).biUnion fun B => blockHit (torsionRows q) (markedCoordinates e B)

theorem all_periodic_hits_bound (D : Finset (Finset (Fin v))) (e : FreePoints U ≃ ZMod N)
    {q : ℕ} (pos : 0<q) :
    ((periodicBlockHits D e q).card:ℝ) ≤
      (freeSizeLayer D U q).card*((N:ℝ)/((q:ℝ)*N.choose q)*N.factorial) := by
  let F := freeSizeLayer D U q
  let hits (B : Finset (Fin v)) := blockHit (torsionRows q) (markedCoordinates e B)
  calc
    _ ≤ ∑ B∈F,((hits B).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _B∈F,(N:ℝ)/((q:ℝ)*N.choose q)*N.factorial := by
      refine sum_le_sum fun B hb => periodic_labelling_probability _ ?_ pos
      exact (marked_coordinates_card e B).trans (mem_filter.mp hb).2
    _ = _ := by simp [F]

theorem detect_periodic_block {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (odd : Odd N) (e : FreePoints U ≃ ZMod N) {g : Perm (ZMod N)} {d : ZMod N} (nz : d≠0)
    {B : Finset (Fin v)} (hd : B∈D) (out : ¬B⊆U)
    (hit : translateMatch (markedCoordinates e B) (markedCoordinates e B) (turn (Equiv.refl _) d) g) :
    g∈periodicBlockHits D e 3 ∪ periodicBlockHits D e 5 := by
  let A := (markedCoordinates e B).map g.toEmbedding
  have sz : A.card=(B \ U).card := (card_map _).trans (marked_coordinates_card e B)
  have non : A.Nonempty := by
    obtain ⟨x,hx,hU⟩ := not_subset.mp out
    exact card_pos.mp (sz.symm ▸ card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hU⟩⟩)
  have lim : A.card≤5 := sz ▸ (card_le_card sdiff_subset).trans_eq (des.1 B hd)
  have event {q : ℕ} (equal : A.card=q) (member : A∈torsionRows q) : g∈periodicBlockHits D e q :=
    mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hd,sz.symm.trans equal⟩,mem_filter.mpr ⟨mem_univ _,member⟩⟩
  rcases small_periodic_sizes odd non lim nz hit with ⟨s,h⟩|⟨s,h⟩
  · exact mem_union_left _ (event s h)
  · exact mem_union_right _ (event s h)

#print axioms marked_coordinates_card
#print axioms all_periodic_hits_bound
#print axioms detect_periodic_block
end
end Erdos722.CyclicPacking
