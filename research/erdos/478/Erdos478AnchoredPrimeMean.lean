import Erdos478WorstAnchoredEnergy
import Erdos478MaximalPrimeMean

/-! A cutoff estimate for the ordinary, untruncated mean of the worst anchored window. -/
namespace Erdos478.AnchoredMass
open Finset Real MaximalWindows
open scoped Classical
noncomputable section

theorem finite_prime_mean {X B D : ℕ} (large : 2≤X) (T Q : ℕ→ℕ) {L : ℝ} (nn : 0≤L)
    (small : ∀ p∈Nat.primesLE X,(p:ℝ)<sqrt X → worstEnergy p (T p) (Q p)≤L)
    (high : ∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p → T p≤B ∧ Q p≤D) :
    primeMean X (fun p => worstEnergy p (T p) (Q p))≤
      L*((sqrt (X:ℝ)+1)/X.primeCounting)+
      2*B*(4*B+1)*log (6*((B:ℝ)+1))*(1+log (min B D:ℕ))/(X.primeCounting*log X) := by
  let P := Nat.primesLE X
  let low := P.filter fun p : ℕ => (p:ℝ)<sqrt X
  let mass (p : ℕ) := anchorMass p B D*log p
  have x1 : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have lx := log_pos x1
  have pc : (0:ℝ)<X.primeCounting := by
    apply Nat.cast_pos.mpr
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨large,Nat.prime_two⟩⟩
  have terms (p : ℕ) (h : p∈P) : worstEnergy p (T p) (Q p)≤
      (if (p:ℝ)<sqrt X then L else 0)+mass p*(2/log X) := by
    have hp := (Nat.mem_primesLE.mp h).2
    have pos := anchor_nonneg p B D
    by_cases lo : (p:ℝ)<sqrt X
    · rw [if_pos lo]
      have ln := log_nonneg (Nat.one_le_cast.mpr hp.one_le)
      have ms : 0≤mass p := mul_nonneg pos ln
      exact (small p h lo).trans (le_add_of_nonneg_right (mul_nonneg ms (div_nonneg (by norm_num) lx.le)))
    · rw [if_neg lo,zero_add]
      obtain ⟨t,q⟩ := high p h (le_of_not_gt lo)
      apply (worst_le_mass hp t q).trans
      have ll := log_le_log (sqrt_pos.mpr (by linarith : (0:ℝ)<X)) (le_of_not_gt lo)
      rw [log_sqrt (Nat.cast_nonneg X)] at ll
      have bound := mul_le_mul_of_nonneg_left ll pos
      change anchorMass p B D≤(anchorMass p B D*log p)*(2/log X)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ lx).mpr
      linarith only [bound]
  have cap := sum_le_sum terms
  rw [sum_add_distrib,←sum_mul] at cap
  have sc : low⊆range (⌊sqrt (X:ℝ)⌋₊+1) := fun p hp => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2.le))
  have cnt := card_le_card sc
  rw [card_range] at cnt
  have rc : (low.card:ℝ)≤(⌊sqrt (X:ℝ)⌋₊:ℝ)+1 := by exact_mod_cast cnt
  have sumlow : (∑ p∈P,if (p:ℝ)<sqrt X then L else 0)≤(sqrt X+1)*L := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ nn
    change (low.card:ℝ)≤sqrt X+1
    linarith only [rc,Nat.floor_le (sqrt_nonneg (X:ℝ))]
  have hm := mul_le_mul_of_nonneg_right (hyperbolic_cost P B D) (div_nonneg (by norm_num : (0:ℝ)≤2) lx.le)
  have comb := cap.trans (add_le_add sumlow hm)
  unfold primeMean
  apply (div_le_div_of_nonneg_right comb pc.le).trans_eq
  field_simp

#print axioms finite_prime_mean
end
end Erdos478.AnchoredMass
