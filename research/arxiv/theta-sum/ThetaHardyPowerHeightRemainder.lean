import ThetaHardyPowerHeightShell

/-! The non-axis reciprocal mass is negligible simultaneously at proportional power-scale cutoffs. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightRemainder
open ThetaHardyPowerHeightShell ThetaHardyPowerHeightMesh ThetaHardyPrimeExceptionFilter
open ThetaHardyLabelMoment ThetaHardySignedTailExceptions ThetaHardyShellTransfer

def exceptional (a b β ε : ℝ) (p : ℕ) := ∃ H : ℕ,a*(p:ℝ)^β≤H ∧ (H:ℝ)≤b*(p:ℝ)^β ∧ ε*log p≤|weighted H H p|

theorem count {a b β ε : ℝ} (ha : 0<a) (hb : 0<b) (pos : 0<β) (half : β<1/2) (he : 0<ε) :
    thin (exceptional a b β ε) := by
  classical
  let η := ε/3
  have ep : 0<η := by dsimp [η];positivity
  obtain ⟨J,jj⟩ := exists_nat_gt (1/η)
  have j : 0<J := by exact_mod_cast (div_pos one_pos ep).trans jj
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr j
  have inv : (1:ℝ)/J≤η := (div_le_iff₀ jp).mpr (by linarith only [(div_lt_iff₀ ep).mp jj])
  obtain ⟨s,sp,K,W⟩ := bounds ha hb pos half j
  let M := spacing s β
  have G : Tendsto M atTop atTop := grows sp pos
  apply shell G K ep (sq_nonneg (2/β))
  filter_upwards [W,G.eventually (simultaneous J K ep j inv)] with k w uniform
  refine ⟨w.1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),w.2.1,?_⟩
  intro n hn
  obtain ⟨loc,H,lo,hi,large⟩ := mem_filter.mp hn
  obtain ⟨left,right⟩ := w.2.2 n loc H lo hi
  by_contra no
  have small := uniform _ n (mem_Ico.mp loc).2 (w.1.trans (mem_Ico.mp loc).1) no H left right
  dsimp [η] at small
  linarith

theorem original {a b β : ℝ} (ha : 0<a) (hb : 0<b) (pos : 0<β) (half : β<1/2)
    {H : ℕ → ℕ} (lo : ∀ᶠ p : ℕ in primes,a*(p:ℝ)^β≤H p) (hi : ∀ᶠ p : ℕ in primes,(H p:ℝ)≤b*(p:ℝ)^β) :
    Tendsto (fun p : ℕ => weighted (H p) (H p) p/log (p:ℝ)) primes (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have good : ∀ᶠ p : ℕ in primes,¬exceptional a b β ε p :=
    show thin (fun p => ¬¬exceptional a b β ε p) from
      mono (count ha hb pos half he) (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [good,lo,hi,odd] with p no left right pr
  have logp := log_pos (show (1:ℝ)<p by exact_mod_cast pr.1.one_lt)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos logp,div_lt_iff₀ logp]
  exact lt_of_not_ge fun e => no ⟨H p,left,right,e⟩

end Arxiv.«2501.03234».ThetaHardyPowerHeightRemainder
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightRemainder.count
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightRemainder.original
