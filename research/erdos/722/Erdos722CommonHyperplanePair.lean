import Erdos722IndependentLocalDirections
import Erdos722JointZeroSites

/-! # Two different translations vanishing on the same hyperplane -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint BinaryFlats FourSymbolTranslations
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem same_plane_pair {q : ℕ} (M : Matching (Cube (q+1))) (t u : Cube (q+1) → Fibre)
    (different : t≠u) (common : zeroSites t=zeroSites u) (sz : (zeroSites t).card=2^q) :
    2^(blockNumber (2^(q+1))/32)*pairCount M t u≤planeMass q := by
  classical
  by_cases pos : 0<pairCount M t u
  · have pt := pos.trans_le (pair_le_fixed M t u)
    have closed := zero_closed_of_fixed pt
    let C := zeroSites t
    let H := (cubeRule (q+1)).blocks
    let A := (univ : Finset H).filter fun B => (B.val∩C).card=2
    have cardA : A.card=twoInside (2^(q+1)) (2^q) := by
      change (H.attach.filter (fun B => (B.val∩C).card=2)).card=_
      rw [filter_attach (fun B => (B∩C).card=2),card_map,card_attach]
      exact (intersection_numbers closed).2.2.1.trans (congrArg _ sz)
    have many := mixed_blocks_many q
    have le : blockNumber (2^(q+1))/32≤A.card := by omega
    have drop := pair_amplification M t u A (by
      intro B hb
      have cut := (mem_filter.mp hb).2
      have size := (cubeRule (q+1)).isBlockDesign.1 B.val B.prop
      have sum := card_sdiff_add_card_inter B.val C
      have two : (univ.filter (fun j => localShift t B j≠0)).card=2 := by
        rw [local_support_block]
        change (B.val\C).card=2
        change (B.val∩C).card=2 at cut
        omega
      have same (j) : localShift t B j=0 ↔ localShift u B j=0 := by
        change t _=0 ↔ u _=0
        rw [←mem_zero_sites,←mem_zero_sites,common]
      have indep (j) : localShift t B j≠0 → localShift t B j≠localShift u B j :=
        pointwise_independent M different common sz pos _
      rw [two_fibre_directions _ _ same indep two,fixed_fibre_cubes,local_support_size,two]
      decide)
    have eq : fixedCount M t=planeMass q := by rw [fixed_count_zero_set,flat_mass closed,sz,planeMass]
    exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) le)).trans drop).trans_eq eq
  · simp [Nat.eq_zero_of_not_pos pos]

#print axioms same_plane_pair
end
end Erdos722.PathTransport
