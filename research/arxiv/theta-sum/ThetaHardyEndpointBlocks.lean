import ThetaHardyEndpointPrimeSquares

/-! Geometric decay of the unsmoothed product cutoff and its cost under Mellin smoothing. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointBlocks
open ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaHardyHyperbolicEndpoint
open ThetaHardyEndpointWeights ThetaRowCorrelations

def radix : ℕ := (2^16)^3
def level (k : ℕ) := radix^k
def keep (k : ℕ) := (2^16)^k
lemma radix_big : 1 < radix := by decide
lemma keep_pos (k : ℕ) : 0 < keep k := by unfold keep;positivity
lemma level_pos (k : ℕ) : 0 < level k := pow_pos (by decide : 0 < radix) _
lemma level_eq (k : ℕ) : level k=keep k^3 := by
  unfold level radix keep
  rw [←pow_mul (2^16:ℕ) 3 k,←pow_mul (2^16:ℕ) k 3,Nat.mul_comm 3 k]
lemma level_next (k : ℕ) : level (k+1)=radix*level k := by simp [level,pow_succ,mul_comm]
lemma level_mono (k : ℕ) : level k ≤ level (k+1) := by
  rw [level_next]
  exact Nat.le_mul_of_pos_left _ (by decide)
lemma level_top : Tendsto level atTop atTop := tendsto_pow_atTop_atTop_of_one_lt radix_big

lemma decay_keep (k : ℕ) : decayAt (keep k)=(1/2:ℝ)^k := by
  unfold decayAt denominatorWeight keep
  push_cast
  rw [show (65536:ℝ)=(2:ℝ)^16 by norm_num,← rpow_pow_comm (by positivity : (0:ℝ) ≤ 2^16)]
  have h : ((2:ℝ)^16)^(1/16:ℝ)=2 := by
    rw [←rpow_natCast_mul (by norm_num : (0:ℝ)≤2) 16]
    norm_num
  rw [h]
  simp [one_div]

theorem geometric : ∃ D : ℝ, 0 < D ∧ ∀ k N : ℕ, level k ≤ N →
    ‖cutoff N-endpoint‖ ≤ D*(1/2:ℝ)^k := by
  obtain ⟨C,hC,H⟩ := estimate
  refine ⟨C+4,by linarith,?_⟩
  intro k N hn
  have hp := keep_pos k
  have hs : keep k ≤ level k := by rw [level_eq];exact Nat.le_self_pow (by decide) _
  have m := H hp (hs.trans hn)
  rw [decay_keep] at m
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr ((level_pos k).trans_le hn)
  have b : (2:ℝ)^k ≤ keep k := by
    change (2:ℝ)^k ≤ (↑((2^16)^k:ℕ):ℝ)
    push_cast;gcongr;norm_num
  have kp : (0:ℝ) < keep k := Nat.cast_pos.mpr hp
  have h : (keep k:ℝ)^3 ≤ N := by exact_mod_cast (level_eq k ▸ hn)
  have small : 4*(keep k:ℝ)^2/N ≤ 4*(1/2:ℝ)^k := by
    rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_le_div_iff₀ np (by positivity)]
    nlinarith only [h,mul_le_mul_of_nonneg_left b (sq_nonneg (keep k:ℝ))]
  linarith only [m,small]

def decrement (d : ℝ) (n : ℕ) := multiplier d n-multiplier d (n+1)
lemma one_multiplier (d : ℝ) : multiplier d 1=1 := by simp [multiplier]
lemma bound {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 0 < n) : multiplier d n ≤ 1 := by
  apply rpow_le_one (by positivity : 0 ≤ 1/(n:ℝ)) _ hd
  exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hn)
lemma dec_nn {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 0 < n) : 0 ≤ decrement d n := by
  apply sub_nonneg.mpr
  apply rpow_le_rpow (by positivity : 0 ≤ 1/(↑(n+1):ℝ)) _ hd
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hn)
  exact_mod_cast Nat.le_succ n

lemma telescope (d : ℝ) {A B : ℕ} (h : A ≤ B) :
    ∑ n∈Ico A B,decrement d n=multiplier d A-multiplier d B := by
  induction B,h using Nat.le_induction with
  | base => simp
  | succ B h ih => rw [sum_Ico_succ_top h,ih,decrement];ring

theorem block_cost {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    ∑ n∈Ico (level k) (level (k+1)),decrement d n ≤ d*log radix := by
  rw [telescope d (level_mono k),level_next]
  have fac : multiplier d (radix*level k)=multiplier d radix*multiplier d (level k) := by
    simp only [multiplier,Nat.cast_mul,one_div,mul_inv_rev]
    rw [mul_rpow (by positivity : 0 ≤ ((level k:ℝ))⁻¹) (by positivity : 0 ≤ (radix:ℝ)⁻¹),mul_comm]
  have rpos : 0 < (radix:ℝ) := Nat.cast_pos.mpr (by decide)
  have E := Real.add_one_le_exp (-(log (radix:ℝ)*d))
  have h : 1-multiplier d radix ≤ d*log (radix:ℝ) := by
    rw [multiplier,one_div,rpow_def_of_pos (inv_pos.mpr rpos),log_inv,neg_mul]
    linarith only [E]
  rw [fac,show multiplier d (level k)-multiplier d radix*multiplier d (level k)=
    multiplier d (level k)*(1-multiplier d radix) by ring]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (bound hd (by decide))) (bound hd (level_pos k))).trans h

#print axioms geometric
#print axioms block_cost
end Arxiv.«2501.03234».ThetaHardyEndpointBlocks
