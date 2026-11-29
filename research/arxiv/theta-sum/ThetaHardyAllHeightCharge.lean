import ThetaHardyMovingCharge

/-! A wider fixed mesh in each prime shell covers the full range of square-root heights. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyAllHeightCharge
open ThetaHardyFullCharge ThetaHardyMaximalCutoffs ThetaHardyShellTransfer ThetaHardyPrimeShellScales
open ThetaHardyMovingCharge (exceptional)
open ThetaHardyHeightScale ThetaPrimeDensity

theorem cap_bounds {J M n K : ℕ}
    (hn : n∈Ico ((J*M)^2) ((2*J*M)^2)) {t : ℝ} (pos : 0<t) (jt : t≤J) (cover : 2*(J:ℝ)≤K*t) :
    (J:ℝ)*M≤√(n:ℝ) ∧ M≤cap n t ∧ cap n t≤K*M := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have l : (J:ℝ)*M≤√(n:ℝ) := (le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by exact_mod_cast lo)
  have h : √(n:ℝ)≤2*J*M := (sqrt_le_left (by positivity)).mpr (by exact_mod_cast hi.le)
  have q : (M:ℝ)≤√(n:ℝ)/t := (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left jt (Nat.cast_nonneg M)).trans (by simpa [mul_comm] using l))
  have z : √(n:ℝ)/t≤(K:ℝ)*M := (div_le_iff₀ pos).mpr (h.trans (by nlinarith only [mul_le_mul_of_nonneg_right cover (Nat.cast_nonneg M)]))
  refine ⟨l,Nat.le_floor q,?_⟩
  exact Nat.floor_le_of_le (by exact_mod_cast z : √(n:ℝ)/t≤((K*M:ℕ):ℝ))

theorem original {t ε : ℝ} (ht : 0<t) (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ X : ℕ,2≤X →
      ((primeSet (exceptional t ε) X).card:ℝ)≤C*X/(log X)^2 := by
  classical
  obtain ⟨J,hJ⟩ := exists_nat_gt (max t (3/ε))
  have jt := (le_max_left t (3/ε)).trans_lt hJ
  have three := (div_lt_iff₀ he).mp ((le_max_right t (3/ε)).trans_lt hJ)
  have j : 0<J := by exact_mod_cast (show (0:ℝ)<J by linarith)
  have eh : 0<ε/3 := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(J:ℝ)/t)
  have cover := ((div_lt_iff₀ ht).mp hK).le
  obtain ⟨B,b,bd⟩ := size K eh
  let c : ℝ := B*(2*J:ℕ)^2
  apply prime_bound (exceptional t ε) (a:=J^2) (pow_pos j 2) (B:=c) (by dsimp [c];positivity)
  have G : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  filter_upwards [G.eventually (good K (ε/3)),G.eventually (logs j eh)] with k goodM logsM
  let M := 2^k
  let X := (2*J*M)^2
  have m : 0<M := pow_pos (by decide) k
  have fx : M^2≤X := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) j)) 2
  have sub : window (exceptional t ε) (J^2*4^k) (J^2*4^(k+1)) ⊆ bad X M K (ε/3) := by
    intro n hn
    obtain ⟨loc,ex⟩ := mem_filter.mp hn
    rw [(endpoints J k).1,(endpoints J k).2] at loc
    have I : n∈Ico ((J*M)^2) X := loc
    have ⟨r,lo,hi⟩ := cap_bounds I ht jt.le cover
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
  have card : ((window (exceptional t ε) (J^2*4^k) (J^2*4^(k+1))).card:ℝ)≤(bad X M K (ε/3)).card := by
    exact_mod_cast card_le_card sub
  apply ((mul_le_mul_of_nonneg_right card (sq_nonneg (1+log (M:ℝ)))).trans (bd M X m fx)).trans_eq
  change B*(((2*J*2^k)^2:ℕ):ℝ)=c*4^k
  dsimp [c]
  push_cast
  rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]]
  ring


end Arxiv.«2501.03234».ThetaHardyAllHeightCharge
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightCharge.original
