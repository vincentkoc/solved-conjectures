import ThetaHardyMaximalCutoffs

/-! Express the moving square-root cutoff on a fixed finite mesh of each geometric shell. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPrimeShellScales
open ThetaHardyHeightScale
open ThetaHardySquareRootCutoff (root)

lemma endpoints (J k : ℕ) :
    J^2*4^k=(J*2^k)^2 ∧ J^2*4^(k+1)=(2*J*2^k)^2 := by
  have eq : 4^k=(2^k)^2 := by rw [show 4=(2:ℕ)^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm 2 k]
  simp only [pow_succ (4:ℕ) k,eq];constructor <;> ring

theorem cap_bounds {J M n : ℕ}
    (hn : n∈Ico ((J*M)^2) ((2*J*M)^2)) {t : ℝ} (ht : 1≤t) (jt : t≤J) :
    (J:ℝ)*M≤√(n:ℝ) ∧ M≤cap n t ∧ cap n t≤2*J*M := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have l : (J:ℝ)*M≤√(n:ℝ) := (le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by exact_mod_cast lo)
  have h : √(n:ℝ)≤2*J*M := (sqrt_le_left (by positivity)).mpr (by exact_mod_cast hi.le)
  have pos : 0<t := by linarith
  have q : (M:ℝ)≤√(n:ℝ)/t := (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left jt (Nat.cast_nonneg M)).trans (by simpa [mul_comm] using l))
  have z := (div_le_self (sqrt_nonneg (n:ℝ)) ht).trans h
  refine ⟨l,Nat.le_floor q,?_⟩
  exact Nat.floor_le_of_le (by exact_mod_cast z : √(n:ℝ)/t≤((2*J*M:ℕ):ℝ))

theorem logs {J : ℕ} (j : 0<J) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ M : ℕ in atTop,∀ n : ℕ,(J*M)^2≤n →
      0<1+log (M:ℝ) ∧ 1+log M≤log n ∧ 1<ε*log n := by
  have g := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [g.eventually_gt_atTop 1,g.eventually_gt_atTop (1/ε),eventually_gt_atTop 0] with M hm e m n lo
  dsimp only [Function.comp_apply] at hm e
  have le : M^2≤n := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left M j) 2).trans lo
  have h := log_le_log (show 0<((M^2:ℕ):ℝ) by positivity) (show ((M^2:ℕ):ℝ)≤n by exact_mod_cast le)
  push_cast at h
  rw [log_pow] at h
  norm_num at h
  have f := (div_lt_iff₀ he).mp e
  exact ⟨by linarith,by linarith,by nlinarith only [f,mul_le_mul_of_nonneg_left h he.le,mul_pos he (lt_trans (by norm_num) hm)]⟩

end Arxiv.«2501.03234».ThetaHardyPrimeShellScales
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeShellScales.cap_bounds
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeShellScales.logs
