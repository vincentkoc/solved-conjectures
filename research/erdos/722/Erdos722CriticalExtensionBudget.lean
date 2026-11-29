import Erdos722CriticalZeroRank
import Erdos722CriticalPositiveRanks
import Erdos722PrescribedPackingBound

/-! Separate the critical rank-zero term before charging the partially prescribed blocks. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv GlobalOverlap PrescribedPacking
noncomputable section

theorem critical_bad_budget {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (big : 16*t^2 ≤ v) (room : 8*U.card*(2*t) ≤ v) :
    4*v*(badExtensions U f D K).card ≤
      (3*v + 4*packingFactor (2*t)*((t-1)*U.card+U.card.choose t))*(extensions U f).card := by
  classical
  let H := D.filter fun B => t ≤ (B∩U).card ∧ ¬B⊆U
  let S (B : Finset (Fin v)) := (extensions U f).filter fun g => B.map g.toEmbedding ∈ K
  let L (a : ℕ) := (neighbors D U a).biUnion S
  let I := Ico 1 t
  let E := (extensions U f).card
  let C := packingFactor (2*t)*E
  have fit : 4*(2*t) ≤ v := by nlinarith [Nat.le_mul_self t]
  have half : 2*U.card ≤ v := by
    have r := Nat.le_mul_of_pos_right (8*U.card) (by omega : 0<2*t)
    omega
  have cover : badExtensions U f D K ⊆ (L 0 ∪ I.biUnion L) ∪ H.biUnion S := by
    intro g hg
    obtain ⟨ext,B,mem,out,hit⟩ := mem_filter.mp hg
    let a := (B∩U).card
    have saw : g ∈ S B := mem_filter.mpr ⟨ext,hit⟩
    have see : g ∈ L a := mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem,rfl⟩,saw⟩
    by_cases zero : a = 0
    · exact mem_union_left _ (mem_union_left _ (zero ▸ see))
    by_cases low : a < t
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨by omega,low⟩,see⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem,by exact Nat.le_of_not_gt low,out⟩,saw⟩)
  have sz := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have per (a : ℕ) : (L a).card ≤ ∑ B ∈ neighbors D U a, hits U B f K := card_biUnion_le
  have zero := (Nat.mul_le_mul_left 4 (per 0)).trans (critical_zero_hits d e ht U f (by omega) big room)
  have positive (a : ℕ) (ha : a ∈ I) : v*(L a).card ≤ C*U.card :=
    (Nat.mul_le_mul_left v (per a)).trans (positive_rank_hits d e U f half fit (mem_Ico.mp ha).1 (mem_Ico.mp ha).2)
  have small : v*(I.biUnion L).card ≤ (t-1)*(C*U.card) := calc
    _ ≤ v*∑ a ∈ I,(L a).card := Nat.mul_le_mul_left v card_biUnion_le
    _ ≤ _ := by
      rw [mul_sum]; simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,I,Nat.card_Ico] using sum_le_sum positive
  have high (B : Finset (Fin v)) (hB : B ∈ H) : v*(S B).card ≤ C := by
    obtain ⟨mem,rank,out⟩ := mem_filter.mp hB
    exact high_hits e U B f half fit (d.1 B mem) rank out
  have num : H.card ≤ U.card.choose t := (card_le_card (show H ⊆ D.filter (fun B => t≤(B∩U).card) from
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)).trans (many_fixed_points d U)
  have last : v*(H.biUnion S).card ≤ U.card.choose t*C := calc
    _ ≤ v*∑ B ∈ H,(S B).card := Nat.mul_le_mul_left v card_biUnion_le
    _ ≤ H.card*C := by rw [mul_sum];simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum high
    _ ≤ _ := Nat.mul_le_mul_right C num
  change 4*(L 0).card ≤ 3*E at zero
  have total := Nat.mul_le_mul_left (4*v) sz
  have z := Nat.mul_le_mul_left v zero
  dsimp only [C] at small last
  change 4*v*(badExtensions U f D K).card ≤ (3*v+4*packingFactor (2*t)*((t-1)*U.card+U.card.choose t))*E
  nlinarith only [total,z,small,last]

#print axioms critical_bad_budget
end
end Erdos722.CriticalPrescriptions
