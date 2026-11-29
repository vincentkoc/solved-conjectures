import ThetaHardyMellinRate
import Mathlib.Data.Nat.Log

/-! Balancing reciprocal numerator and denominator errors saves 1/33 in the product cutoff. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointPowerSaving
open ThetaHardyEndpointDenominators ThetaHardyHyperbolicEndpoint ThetaHardyEndpointBlocks

def base : ℕ := 2^33
def saving : ℝ := 1/33
lemma saving_pos : 0 < saving := by norm_num [saving]
lemma balanced (k : ℕ) : base^k = 2^k*(keep k)^2 := by
  unfold base keep
  rw [show (2:ℕ)^33=2*(2^16)^2 by norm_num,mul_pow,←pow_mul (2^16:ℕ) 2 k,←pow_mul (2^16:ℕ) k 2,Nat.mul_comm 2 k]
lemma root_base (k : ℕ) : ((base:ℝ)^k)^saving=(2:ℝ)^k := by
  rw [←rpow_pow_comm (Nat.cast_nonneg base)]
  congr 1
  change ((↑((2:ℕ)^33):ℝ))^(1/33:ℝ)=2
  rw [Nat.cast_pow,Nat.cast_ofNat,←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) 33]
  norm_num

theorem power_saving : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
    ‖cutoff n-endpoint‖ ≤ D*(n:ℝ)^(-saving) := by
  obtain ⟨C,hC,H⟩ := estimate
  refine ⟨2*(C+4),by linarith,?_⟩
  intro n hn
  let k := Nat.log base n
  have low : base^k ≤ n := Nat.pow_log_le_self base hn.ne'
  have high : n < base^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < base) n
  have hkeep : keep k ≤ base^k := by
    rw [balanced]
    exact (Nat.le_self_pow (by decide : 2≠0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have a := H (keep_pos k) (hkeep.trans low)
  rw [decay_keep] at a
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have num : 4*(keep k:ℝ)^2/n ≤ 4*(1/2:ℝ)^k := by
    rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_le_div_iff₀ npos (by positivity)]
    have h : (2:ℝ)^k*(keep k:ℝ)^2 ≤ n := by exact_mod_cast ((balanced k) ▸ low)
    linarith only [h]
  have small : ‖cutoff n-endpoint‖ ≤ (C+4)*(1/2:ℝ)^k := by linarith only [a,num]
  have root : (n:ℝ)^saving ≤ (2:ℝ)^(k+1) := (rpow_le_rpow npos.le
    (by exact_mod_cast high.le : (n:ℝ) ≤ (base:ℝ)^(k+1)) saving_pos.le).trans_eq (root_base _)
  have compare : (1/2:ℝ)^k ≤ 2*(n:ℝ)^(-saving) := by
    rw [div_pow,one_pow,rpow_neg npos.le,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (rpow_pos_of_pos npos _),
      one_mul]
    simpa [pow_succ,mul_comm] using root
  exact small.trans ((mul_le_mul_of_nonneg_left compare (by linarith : 0 ≤ C+4)).trans_eq (by ring))

#print axioms power_saving
end Arxiv.«2501.03234».ThetaHardyEndpointPowerSaving
