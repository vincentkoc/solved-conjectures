import ThetaHardyPowerHeightMesh

/-! Match geometric prime shells to the sixty-fourth-power window in the low-denominator sieve. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyUniformPrimeShell

def sieve (k : ℕ) := 2^(k/32+1)
def step (k : ℕ) := 1+log ((2^k:ℕ):ℝ)
def sample (k : ℕ) := (Ico (4^k) (4^(k+1))).filter Nat.Prime

lemma four (k : ℕ) : 4^k=2^(2*k) := by rw [show 4=(2:ℕ)^2 by decide,←pow_mul]

lemma bound (k : ℕ) : 2≤ sieve k ∧ 4^(k+1)≤(sieve k)^64 ∧ (sieve k)^64≤2^64*4^k := by
  have e : (sieve k)^64=2^((k/32+1)*64) := by rw [sieve,←pow_mul]
  refine ⟨Nat.le_self_pow (by omega : k/32+1≠0) 2,?_,?_⟩
  · rw [four,e]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [four,e,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma valid {k p : ℕ} (u : 1<k) (mem : p∈sample k) : p.Prime ∧ sieve k<p ∧ p≤(sieve k)^64 := by
  obtain ⟨loc,pr⟩ := mem_filter.mp mem
  obtain ⟨lo,hi⟩ := mem_Ico.mp loc
  refine ⟨pr,lt_of_lt_of_le ?_ lo,hi.le.trans (bound k).2.1⟩
  rw [sieve,four]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma budget (k : ℕ) : ((k:ℝ)+1)*(sieve k:ℝ)^64/log (sieve k:ℝ)≤(32/log 2)*2^64*(4:ℝ)^k := by
  have pos : 0<log (2:ℝ) := log_pos (by norm_num)
  have q : 0<log (sieve k:ℝ) := log_pos (by exact_mod_cast (bound k).1 : (1:ℝ)< sieve k)
  have eq : log (sieve k:ℝ)=((k/32:ℕ)+1:ℝ)*log 2 := by simp only [sieve,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add,Nat.cast_one]
  have nat : k+1≤32*(k/32+1) := by omega
  have z : ((k:ℝ)+1)≤32*((k/32:ℕ)+1:ℝ) := by exact_mod_cast nat
  have ratio : ((k:ℝ)+1)/log (sieve k:ℝ)≤32/log 2 := by
    rw [div_le_div_iff₀ q pos,eq];nlinarith only [mul_le_mul_of_nonneg_right z pos.le]
  have card : (sieve k:ℝ)^64≤2^64*(4:ℝ)^k := by exact_mod_cast (bound k).2.2
  calc
    _ = (((k:ℝ)+1)/log (sieve k:ℝ))*(sieve k:ℝ)^64 := by ring
    _ ≤ (32/log 2)*(2^64*(4:ℝ)^k) := mul_le_mul ratio card (pow_nonneg (Nat.cast_nonneg (sieve k)) 64) (div_nonneg (by norm_num) pos.le)
    _ = _ := by ring

end Arxiv.«2501.03234».ThetaHardyUniformPrimeShell
#print axioms Arxiv.«2501.03234».ThetaHardyUniformPrimeShell.budget
