import ThetaHardySignedTailExceptions
import ThetaHardySignedTailMesh
import ThetaHardyPrimeChargeLimits

/-! Non-axis reciprocal mass is o(log p) on the quantitative prime filter at a square-root cutoff. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailMoving
open ThetaHardyLabelMoment ThetaHardyHeightScale ThetaHardyPrimeShellScales ThetaHardyPrimeExceptionFilter
open ThetaHardyShellTransfer ThetaHardySignedTailExceptions ThetaPrimeDensity

def error (p : ℕ) := weighted (cap p 5) (cap p 5) p

theorem exceptions {ε : ℝ} (he : 0<ε) : thin (fun p => ε*log p≤|error p|) := by
  classical
  let η := ε/4
  have pos : 0<η := by dsimp [η];positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/η)
  have j : 0<J := by exact_mod_cast (div_pos one_pos pos).trans hJ
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr j
  have inv : (1:ℝ)/J≤η := (div_le_iff₀ jp).mpr (by linarith only [(div_lt_iff₀ pos).mp hJ])
  let A := 5*J
  let K := 2*A
  have ap : 0<A := Nat.mul_pos (by decide) j
  obtain ⟨B,b,bd⟩ := ThetaHardySignedTailExceptions.bound K pos
  let c := B*(2*A:ℕ)^2
  apply prime_bound _ (a:=A^2) (pow_pos ap 2) (B:=c) (by dsimp [c];positivity)
  have G : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  filter_upwards [G.eventually (ThetaHardySignedTailMesh.centered J K j),G.eventually (logs ap pos)] with k variation sizes
  let M := 2^k
  let X := (2*A*M)^2
  have m : 0<M := pow_pos (by decide) k
  have mx : M^2≤X := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) ap)) 2
  have sub : window (fun p => ε*log p≤|error p|) (A^2*4^k) (A^2*4^(k+1))⊆bad X M K η := by
    intro n hn
    obtain ⟨loc,wrong⟩ := mem_filter.mp hn
    rw [(endpoints A k).1,(endpoints A k).2] at loc
    have I : n∈Ico ((A*M)^2) X := loc
    have I' : n∈Ico ((5*(J*M))^2) ((2*5*(J*M))^2) := by simpa [X,A,Nat.mul_assoc, ← Nat.mul_assoc 2 5] using I
    obtain ⟨_,lo,up⟩ := cap_bounds I' (t:=5) (by norm_num) (by norm_num)
    have hi : cap n 5≤K*M := by simpa [K,A,Nat.mul_assoc, ← Nat.mul_assoc 2 5] using up
    let q := cap n 5/M
    have qk : q≤K := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K m)
    by_contra outside
    have ref : |weighted (q*M) (q*M) n|<η*(1+log M) := lt_of_not_ge (fun z => outside
      (mem_biUnion.mpr ⟨q,mem_Iic.mpr qk,mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp I).2,z⟩⟩))
    have v := variation n _ lo hi
    obtain ⟨lp,le,lt⟩ := sizes n (mem_Ico.mp I).1
    change 0<1+log (M:ℝ) at lp
    change 1+log M≤log n at le
    have invBound : (1+log M)/J≤η*(1+log M) := by
      rw [div_eq_inv_mul];simpa [one_div] using mul_le_mul_of_nonneg_right inv lp.le
    have triangle : |error n|≤|error n-weighted (q*M) (q*M) n|+|weighted (q*M) (q*M) n| := by
      simpa using abs_add_le (error n-weighted (q*M) (q*M) n) (weighted (q*M) (q*M) n)
    change |error n-weighted (q*M) (q*M) n|≤(1+log M)/J+1 at v
    change ε*log n≤|error n| at wrong
    change 1<η*log n at lt
    have inc := mul_le_mul_of_nonneg_left le pos.le
    dsimp [η] at inc invBound lt ref
    linarith
  have card : ((window (fun p => ε*log p≤|error p|) (A^2*4^k) (A^2*4^(k+1))).card:ℝ)≤(bad X M K η).card := by
    exact_mod_cast card_le_card sub
  apply ((mul_le_mul_of_nonneg_right card (sq_nonneg (1+log (M:ℝ)))).trans (bd M X m mx)).trans_eq
  change B*(((2*A*2^k)^2:ℕ):ℝ)=c*4^k
  dsimp [c]
  push_cast
  rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]]
  ring

theorem original : Tendsto (fun p : ℕ => error p/log p) primes (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have good : ∀ᶠ (p : ℕ) in primes,¬(ε*log p≤|error p|) := by
    change thin (fun p : ℕ => ¬¬(ε*log p≤|error p|))
    exact mono (exceptions he) (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [good,odd] with p g pr
  have lp := log_pos (show (1:ℝ)<p by exact_mod_cast pr.1.one_lt)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos lp,div_lt_iff₀ lp]
  exact lt_of_not_ge g

end Arxiv.«2501.03234».ThetaHardySignedTailMoving
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailMoving.exceptions
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailMoving.original
