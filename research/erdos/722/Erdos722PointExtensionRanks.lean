import Erdos722PointExtensionCounts
import Erdos722PrescribedPointIncidence
import Erdos722FreePointDenominator
import Erdos722SteinerSphereUpperBound

/-! Per-block and per-rank estimates on a fibre of point extensions. -/
namespace Erdos722.PrescribedPacking
open Finset Equiv GlobalOverlap PoissonOverlap
noncomputable section

def hits {v : ℕ} (U B : Finset (Fin v)) (f : Perm (Fin v)) (K : Finset (Finset (Fin v))) :=
  ((extensions U f).filter fun g => B.map g.toEmbedding∈K).card

theorem scaled_hits {v k : ℕ} (U B : Finset (Fin v)) (f : Perm (Fin v))
    (K : Finset (Finset (Fin v))) (room : 2*U.card≤v) (large : 4*k≤v) (size : B.card=k) :
    v^(k-(B∩U).card)*hits U B f K ≤
      packingFactor k*(extensions U f).card*(K.filter ((B∩U).map f.toEmbedding⊆·)).card := by
  have lim := block_extension_hits U B f K
  have outside : (B\U).card=k-(B∩U).card := by rw [card_sdiff,inter_comm U B,size]
  have free : Uᶜ.card=v-U.card := by simp [Finset.card_compl]
  rw [outside,free] at lim
  have num := free_denominator (b:=k-(B∩U).card) room large (Nat.sub_le ..)
  calc
    _ ≤ _ := Nat.mul_le_mul_right (hits U B f K) num
    _ = packingFactor k*((v-U.card).choose (k-(B∩U).card)*hits U B f K) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left _ lim).trans_eq (by ac_rfl)

theorem high_hits {v t k : ℕ} {K : Finset (Finset (Fin v))} (design : K.IsBlockDesign t k)
    (U B : Finset (Fin v)) (f : Perm (Fin v)) (room : 2*U.card≤v) (large : 4*k≤v)
    (size : B.card=k) (high : t≤(B∩U).card) (out : ¬B⊆U) :
    v*hits U B f K ≤ packingFactor k*(extensions U f).card := by
  have diff : (B∩U)⊂B := by
    exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun eq => out (eq ▸ inter_subset_right)⟩
  have rank := card_lt_card diff
  have one : v≤v^(k-(B∩U).card) := Nat.le_self_pow (by omega) _
  have cap := through_large design ((B∩U).map f.toEmbedding) (by simpa using high)
  simpa only [Nat.mul_one] using (Nat.mul_le_mul_right (hits U B f K) one).trans
    ((scaled_hits U B f K room large size).trans (Nat.mul_le_mul_left _ cap))

theorem low_rank_hits {v t k a : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (target : K.IsBlockDesign t k)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (room : 2*U.card≤v) (large : 4*k≤v)
    (gap : 2*t<k) (ha : a<t) :
    v*(∑ B∈neighbors D U a,hits U B f K) ≤ packingFactor k*(extensions U f).card := by
  let C := packingFactor k*(extensions U f).card
  have vp : 0<v := by omega
  have hU : U.card≤v := by omega
  have hsmall := sphere_flag_bound design ha.le U
  have bin : 0<(k-a).choose (t-a) := Nat.choose_pos (by omega)
  have lens : (neighbors D U a).card≤v^a*v^(t-a) := (Nat.le_mul_of_pos_left _ bin).trans
    (hsmall.trans (Nat.mul_le_mul ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hU _))
      ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))))
  apply low_power_cost vp ha.le gap
  rw [mul_sum]
  calc
    _ ≤ ∑ _B∈neighbors D U a,C*v^(t-a) := by
      apply sum_le_sum
      intro B hB
      obtain ⟨mem,idx⟩ := mem_filter.mp hB
      have bound := scaled_hits U B f K room large (design.1 B mem)
      have cap := through_small target (by omega) ((B∩U).map f.toEmbedding) (by simpa only [card_map,idx] using ha.le)
      rw [card_map,idx] at cap
      rw [idx] at bound
      exact bound.trans (Nat.mul_le_mul_left _ cap)
    _ = (neighbors D U a).card*(C*v^(t-a)) := by simp
    _ ≤ (v^a*v^(t-a))*(C*v^(t-a)) := Nat.mul_le_mul_right _ lens
    _ = _ := by dsimp [C]; ring

#print axioms hits
#print axioms scaled_hits
#print axioms high_hits
#print axioms low_rank_hits
end
end Erdos722.PrescribedPacking
