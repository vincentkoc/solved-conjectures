import ThetaHardyRelativeCutoffCount

/-! A concrete double-logarithmic cutoff has at most three values above the square root of a prime-counting cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyDoubleLogCutoff

def height (p : ℕ) := Nat.log 2 (Nat.log 2 p)+1
def choices (k : ℕ) := Icc (Nat.log 2 k+1) (Nat.log 2 k+3)

lemma log_grows : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (2^j)] with n le
  exact (Nat.le_log_iff_pow_le (by decide : 1<2) (by have := pow_pos (by decide : 0<2) j;omega)).mpr le

theorem grows : Tendsto height atTop atTop := (tendsto_add_atTop_nat 1).comp (log_grows.comp log_grows)

lemma count (k : ℕ) : (choices k).card=3 := by
  rw [choices,Nat.card_Icc];omega

lemma small {p k : ℕ} (h : p≤4^(k+1)) : height p≤2*(k+1)+1 := by
  have b := Nat.log_mono_right (b:=2) h
  rw [ThetaHardyUniformPrimeShell.four, Nat.log_pow (by decide : 1<2)] at b
  exact Nat.succ_le_succ ((Nat.log_le_self 2 _).trans b)

theorem inside {k p : ℕ} (h : 1≤k) (lo : 2^k≤p) (hi : p≤4^(k+1)) : height p∈choices k := by
  have bot := Nat.log_mono_right (b:=2) lo
  rw [Nat.log_pow (by decide : 1<2)] at bot
  have top := Nat.log_mono_right (b:=2) hi
  rw [ThetaHardyUniformPrimeShell.four,Nat.log_pow (by decide : 1<2)] at top
  have span := Nat.log_mono_right (b:=2) (top.trans (show 2*(k+1)≤(k*2)*2 by omega))
  rw [Nat.log_mul_base (by decide) (by positivity),Nat.log_mul_base (by decide) (by omega)] at span
  refine mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.log_mono_right bot),?_⟩
  unfold height
  omega

theorem below_sieve : ∀ᶠ k : ℕ in atTop,∀ j∈choices k,j≤ThetaHardyUniformPrimeShell.sieve k := by
  have decay := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have large : ∀ᶠ m : ℕ in atTop,100*(m:ℝ)<2^m := by
    filter_upwards [decay.eventually_lt_const (by norm_num : (0:ℝ)<1/100)] with m z
    rw [pow_one,div_lt_iff₀ (by positivity)] at z
    linarith
  obtain ⟨F,f⟩ := eventually_atTop.mp large
  filter_upwards [eventually_ge_atTop (32*(F+2))] with k big j mem
  have m : F≤k/32 := by omega
  have C := f (k/32) m
  have nat : 100*(k/32)<2^(k/32) := by exact_mod_cast C
  have b := (mem_Icc.mp mem).2
  have l := Nat.log_le_self 2 k
  unfold ThetaHardyUniformPrimeShell.sieve
  rw [pow_succ]
  omega

end Arxiv.«2501.03234».ThetaHardyDoubleLogCutoff
#print axioms Arxiv.«2501.03234».ThetaHardyDoubleLogCutoff.inside
#print axioms Arxiv.«2501.03234».ThetaHardyDoubleLogCutoff.below_sieve
