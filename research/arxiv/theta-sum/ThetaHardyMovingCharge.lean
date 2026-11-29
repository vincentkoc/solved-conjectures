import ThetaHardyPrimeShellScales
import ThetaHardyShellTransfer

/-! Outside O(X/log² X) primes the moving signed count and reciprocal mass are both small. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMovingCharge
open ThetaHardyFullCharge ThetaHardyMaximalCutoffs ThetaHardyShellTransfer ThetaHardyPrimeShellScales
open ThetaHardyHeightScale ThetaPrimeDensity

def exceptional (t ε : ℝ) (n : ℕ) : Prop :=
  ε*√(n:ℝ)*log n≤|countCharge n (cap n t)| ∨ ε*(log n)^2≤|massCharge n (cap n t)|

theorem original {t ε : ℝ} (ht : 1≤t) (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ X : ℕ,2≤X →
      ((primeSet (exceptional t ε) X).card:ℝ)≤C*X/(log X)^2 := by
  classical
  obtain ⟨J,hJ⟩ := exists_nat_gt (max t (3/ε))
  have jt := (le_max_left t (3/ε)).trans_lt hJ
  have three := (div_lt_iff₀ he).mp ((le_max_right t (3/ε)).trans_lt hJ)
  have j : 0<J := by exact_mod_cast (show (0:ℝ)<J by linarith)
  have eh : 0<ε/3 := by positivity
  obtain ⟨B,b,bd⟩ := size (2*J) eh
  let c : ℝ := B*(2*J:ℕ)^2
  apply prime_bound (exceptional t ε) (a:=J^2) (pow_pos j 2) (B:=c) (by dsimp [c];positivity)
  have G : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  filter_upwards [G.eventually (good (2*J) (ε/3)),G.eventually (logs j eh)] with k goodM logsM
  let M := 2^k
  let X := (2*J*M)^2
  have m : 0<M := pow_pos (by decide) k
  have fx : M^2≤X := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) j)) 2
  have sub : window (exceptional t ε) (J^2*4^k) (J^2*4^(k+1)) ⊆ bad X M (2*J) (ε/3) := by
    intro n hn
    obtain ⟨loc,ex⟩ := mem_filter.mp hn
    rw [(endpoints J k).1,(endpoints J k).2] at loc
    have I : n∈Ico ((J*M)^2) X := loc
    have ⟨r,lo,hi⟩ := cap_bounds I ht jt.le
    have ⟨L,sm,small⟩ := logsM n (mem_Ico.mp I).1
    change 0<1+log (M:ℝ) at L
    change 1+log M≤log n at sm
    have lp := L.trans_le sm
    by_contra outside
    obtain ⟨count,mass⟩ := goodM X n _ (mem_Ico.mp I).2 lo hi outside
    change |countCharge n (cap n t)|≤2*((M:ℝ)*(1+log M)) at count
    change |massCharge n (cap n t)|≤ε/3*(1+log M)^2+(1+log M) at mass
    rcases ex with ec|em
    · have a : 2*(M:ℝ)<ε*√(n:ℝ) := by
        have v := mul_lt_mul_of_pos_right three (Nat.cast_pos.mpr m)
        nlinarith only [v,mul_le_mul_of_nonneg_left r he.le,(Nat.cast_pos.mpr m : 0<(M:ℝ))]
      have strict := (mul_le_mul_of_nonneg_left sm (show 0≤2*(M:ℝ) by positivity)).trans_lt (mul_lt_mul_of_pos_right a lp)
      nlinarith only [strict,count,ec]
    · have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ L.le sm 2) eh.le
      have f := mul_lt_mul_of_pos_right small lp
      exact (not_lt_of_ge em) (mass.trans_lt (by nlinarith only [z,f,sm,mul_pos he (sq_pos_of_pos lp)]))
  have card : ((window (exceptional t ε) (J^2*4^k) (J^2*4^(k+1))).card:ℝ)≤(bad X M (2*J) (ε/3)).card := by
    exact_mod_cast card_le_card sub
  apply ((mul_le_mul_of_nonneg_right card (sq_nonneg (1+log (M:ℝ)))).trans (bd M X m fx)).trans_eq
  change B*(((2*J*2^k)^2:ℕ):ℝ)=c*4^k
  dsimp [c]
  push_cast
  rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]]
  ring

end Arxiv.«2501.03234».ThetaHardyMovingCharge
#print axioms Arxiv.«2501.03234».ThetaHardyMovingCharge.original
