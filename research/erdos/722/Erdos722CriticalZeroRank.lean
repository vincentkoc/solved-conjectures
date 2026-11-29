import Erdos722CriticalFreeChoices
import Erdos722CriticalMeanDecay
import Erdos722PointExtensionRanks

/-! Blocks disjoint from the prescribed points consume a bounded fraction of critical completions. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv GlobalOverlap PoissonOverlap PrescribedPacking
noncomputable section

theorem critical_block_product {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (fits : 2*t ≤ v) (big : 16*t^2 ≤ v) : 16*D.card*K.card ≤ 9*v.choose (2*t) := by
  have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr (by omega)
  have bp : 16*(t:ℝ)^2 ≤ v := by exact_mod_cast big
  have err := (critical_mean_error d e ht fits (by omega)).2
  have rate := (critical_rate_half ht).2
  have signed := (mul_le_mul_of_nonneg_left (le_abs_self (overlapMean (2*t) D K - criticalRate t)) vp.le).trans err
  have small : overlapMean (2*t) D K - criticalRate t ≤ 1/16 := by
    apply le_of_mul_le_mul_left (a := (v:ℝ)) _ vp
    linarith only [signed,bp]
  have mean : overlapMean (2*t) D K ≤ 9/16 := by linarith only [small,rate]
  have pos : 0 < ((v.choose (2*t):ℕ):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos fits)
  have bound := (div_le_iff₀ pos).mp mean
  exact_mod_cast (by nlinarith only [bound] : 16*(D.card:ℝ)*K.card ≤ 9*(v.choose (2*t):ℝ))

theorem zero_rank_sum {v k : ℕ} (U : Finset (Fin v)) (f : Perm (Fin v))
    (D K : Finset (Finset (Fin v))) (sizes : ∀ B ∈ D, B.card = k) :
    (v-U.card).choose k*(∑ B ∈ neighbors D U 0, hits U B f K) ≤
      D.card*K.card*(extensions U f).card := by
  classical
  have bound (B : Finset (Fin v)) (hB : B ∈ neighbors D U 0) :
      (v-U.card).choose k*hits U B f K ≤ (extensions U f).card*K.card := by
    obtain ⟨mem,rank⟩ := mem_filter.mp hB
    have rem : (B\U).card = k := by rw [card_sdiff,inter_comm U B,rank,Nat.sub_zero,sizes B mem]
    have lim := block_extension_hits U B f K
    rw [rem,show Uᶜ.card = v - U.card by simp [Finset.card_compl]] at lim
    exact lim.trans (Nat.mul_le_mul_left _ (card_filter_le ..))
  rw [mul_sum]
  have sum := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at sum
  exact sum.trans ((Nat.mul_le_mul_right _ (show (neighbors D U 0).card ≤ D.card from card_filter_le ..)).trans_eq (by ring))

theorem critical_zero_hits {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (fits : 2*t ≤ v) (big : 16*t^2 ≤ v)
    (room : 8*U.card*(2*t) ≤ v) :
    4*(∑ B ∈ neighbors D U 0, hits U B f K) ≤ 3*(extensions U f).card := by
  let Z := ∑ B ∈ neighbors D U 0, hits U B f K
  let E := (extensions U f).card
  let V := v.choose (2*t)
  have vp : 0 < v := by omega
  have pp : 0 < V := Nat.choose_pos fits
  have budget := Nat.mul_le_mul_right E (critical_block_product d e ht fits big)
  have frac := Nat.mul_le_mul_right Z (free_choose_fraction vp (by omega : 0 < 2*t) room)
  have count := zero_rank_sum U f D K d.1
  change (v - U.card).choose (2*t)*Z ≤ D.card*K.card*E at count
  change 7*V*Z ≤ 8*(v-U.card).choose (2*t)*Z at frac
  change 16*D.card*K.card*E ≤ 9*V*E at budget
  change 4*Z ≤ 3*E
  apply Nat.le_of_mul_le_mul_left _ pp
  nlinarith only [frac,count,budget]

#print axioms critical_block_product
#print axioms zero_rank_sum
#print axioms critical_zero_hits
end
end Erdos722.CriticalPrescriptions
