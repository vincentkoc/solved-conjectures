import Erdos722DistinctFlatBlocks
import Erdos722JointFillingProduct

/-! # Two translations with different hyperplanes of zeros -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint BinaryFlats FourSymbolTranslations
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private def contained {d : ℕ} (C : Finset (Cube d)) :=
  (univ : Finset (cubeRule d).blocks).filter fun B => B.val⊆C

private theorem contained_card {d : ℕ} {C : Finset (Cube d)} (hc : Closed C) :
    (contained C).card=fourInside C.card := by
  let H := (cubeRule d).blocks
  change (H.attach.filter (fun B => B.val⊆C)).card=_
  rw [filter_attach (fun B => B⊆C),card_map,card_attach,←(intersection_numbers hc).1]
  apply congrArg card
  ext B
  simp only [mem_filter]
  apply and_congr_right
  intro hb
  have size := (cubeRule d).isBlockDesign.1 B hb
  constructor
  · intro h
    rw [inter_eq_left.mpr h,size]
  · intro eq
    have same : B∩C=B := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact same ▸ inter_subset_right (s₁:=B) (s₂:=C)

private theorem fixed_at_block {d : ℕ} (t : Cube d → Fibre) (B : (cubeRule d).blocks) :
    Nat.card {q // fixedBy (localShift t B) q}=fixedAtWeight (B.val\zeroSites t).card := by
  rw [fixed_fibre_cubes,local_support_size,local_support_block]

private theorem nonzero_weight_le {j : ℕ} (h : 0<j) : fixedAtWeight j≤5760 := by
  unfold fixedAtWeight
  split <;> omega

theorem distinct_plane_pair {q : ℕ} (hq : 2≤q) (M : Matching (Cube (q+1))) (t u : Cube (q+1) → Fibre)
    (ht : Closed (zeroSites t)) (hu : Closed (zeroSites u))
    (st : (zeroSites t).card=2^q) (su : (zeroSites u).card=2^q) (diff : zeroSites t≠zeroSites u) :
    2^(blockNumber (2^(q+1))/32)*pairCount M t u≤planeMass q := by
  let C := zeroSites t
  let D := zeroSites u
  let A := contained C \ contained (C∩D)
  have sub : contained (C∩D)⊆contained C := fun B hb =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.trans inter_subset_left⟩
  have ca : A.card=fourInside C.card-fourInside (C∩D).card := by
    dsimp only [A]
    rw [card_sdiff_of_subset sub,contained_card ht,contained_card (closed_inter ht hu)]
  have cut := distinguishing_blocks_many hq ht hu st su diff
  rw [←ca] at cut
  have drop := pair_amplification M t u A (by
    intro B hb
    obtain ⟨inside,out⟩ := mem_sdiff.mp hb
    have ct : B.val⊆C := (mem_filter.mp inside).2
    have du : ¬B.val⊆D := fun d => out (mem_filter.mpr ⟨mem_univ _,subset_inter ct d⟩)
    have z : B.val\C=∅ := sdiff_eq_empty_iff_subset.mpr ct
    have p : 0<(B.val\D).card := card_pos.mpr (sdiff_nonempty.mpr du)
    have b := local_pair_le_right (localShift t B) (localShift u B)
    rw [fixed_at_block] at b ⊢
    change 2*localPair _ _≤fixedAtWeight (B.val\C).card
    rw [z,card_empty]
    have le := b.trans (nonzero_weight_le p)
    change 2*localPair _ _≤55296
    omega)
  have eq : fixedCount M t=planeMass q := by rw [fixed_count_zero_set,flat_mass ht,st,planeMass]
  exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) cut)).trans drop).trans_eq eq

#print axioms distinct_plane_pair
end
end Erdos722.PathTransport
