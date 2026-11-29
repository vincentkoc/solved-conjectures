import Erdos722PointExtensionRanks

/-! Retain the prescribed-set size in the positive intersection ranks at critical block size. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv GlobalOverlap PoissonOverlap PrescribedPacking
noncomputable section

theorem positive_rank_decay {v m t a C Z : ℕ} (vp : 0 < v) (mv : m ≤ v) (ap : 0 < a) (at' : a ≤ t)
    (bound : v^(2*t-a)*Z ≤ (m^a*v^(t-a))*(C*v^(t-a))) : v*Z ≤ C*m := by
  let r := a-1
  have ar : a = r+1 := by dsimp [r]; omega
  have e : 2*t-a = (t-a)+(t-a)+a := by omega
  have main : v^a*Z ≤ C*m^a := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos vp (n := (t-a)+(t-a)))
    rw [e,pow_add] at bound
    calc
      _ = (v^((t-a)+(t-a))*v^a)*Z := by ac_rfl
      _ ≤ _ := bound
      _ = _ := by rw [pow_add];ring
  have small := Nat.pow_le_pow_left mv r
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos vp (n := r))
  rw [ar,pow_succ,pow_succ] at main
  calc
    _ = v^r*v*Z := by ac_rfl
    _ ≤ C*(m^r*m) := main
    _ ≤ C*(v^r*m) := Nat.mul_le_mul_left C (Nat.mul_le_mul_right m small)
    _ = _ := by ac_rfl

theorem positive_rank_hits {v t a : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t (2*t)) (target : K.IsBlockDesign t (2*t))
    (U : Finset (Fin v)) (f : Perm (Fin v)) (room : 2*U.card ≤ v) (large : 4*(2*t) ≤ v)
    (pos : 0 < a) (rank : a < t) :
    v*(∑ B ∈ neighbors D U a, hits U B f K) ≤ packingFactor (2*t)*(extensions U f).card*U.card := by
  let C := packingFactor (2*t)*(extensions U f).card
  have flag := sphere_flag_bound design rank.le U
  have bin : 0 < (2*t-a).choose (t-a) := Nat.choose_pos (by omega)
  have lens : (neighbors D U a).card ≤ U.card^a*v^(t-a) := (Nat.le_mul_of_pos_left _ bin).trans
    (flag.trans (Nat.mul_le_mul (Nat.choose_le_pow ..)
      ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))))
  apply positive_rank_decay (by omega) (by omega) pos rank.le
  rw [mul_sum]
  calc
    _ ≤ ∑ _B ∈ neighbors D U a, C*v^(t-a) := by
      apply sum_le_sum
      intro B hB
      obtain ⟨mem,idx⟩ := mem_filter.mp hB
      have bound := scaled_hits U B f K room large (design.1 B mem)
      have cap := through_small target (by omega) ((B∩U).map f.toEmbedding)
        (by simpa only [card_map,idx] using rank.le)
      rw [card_map,idx] at cap
      rw [idx] at bound
      exact bound.trans (Nat.mul_le_mul_left _ cap)
    _ = (neighbors D U a).card*(C*v^(t-a)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ lens

#print axioms positive_rank_decay
#print axioms positive_rank_hits
end
end Erdos722.CriticalPrescriptions
