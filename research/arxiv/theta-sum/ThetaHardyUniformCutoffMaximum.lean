import ThetaHardyUniformMeshExceptions
import ThetaHardyUniformCutoffCells

/-! A single prime exception bound controls every reciprocal cutoff up to a constant times the square root. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyUniformCutoffMaximum
open ThetaHardyUniformPrimeShell ThetaHardyUniformMeshEnergy ThetaHardyUniformCutoffCells
open ThetaHardyLabelMoment ThetaHardyShellTransfer ThetaHardyPrimeExceptionFilter

def exceptional (B ε : ℝ) (p : ℕ) := ∃ H : ℕ,(H:ℝ)≤B*√(p:ℝ) ∧ ε*log p≤|weighted H H p|

theorem original {B ε : ℝ} (b : 0<B) (e : 0<ε) : thin (exceptional B ε) := by
  classical
  let η := ε/4
  have ep : 0<η := by dsimp [η];positivity
  obtain ⟨J,jj⟩ := exists_nat_gt (max (1/η) (2*B))
  have ji := (le_max_left ..).trans_lt jj
  have j : 0<J := by exact_mod_cast (div_pos one_pos ep).trans ji
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr j
  have jb := (le_max_right ..).trans jj.le
  have inv : (1:ℝ)/J≤η := (div_le_iff₀ jp).mpr (by linarith only [(div_lt_iff₀ ep).mp ji])
  let K := 2*J
  obtain ⟨F,fits⟩ := eventually_atTop.mp (ThetaHardySignedTailMesh.centered J K j)
  let L := K*F+J
  let bound := (L:ℝ)*(harmonic L:ℝ)
  have G : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have T := tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4))
  obtain ⟨C,c,est⟩ := ThetaHardyUniformMeshExceptions.original K ep
  apply mono (Q:=fun n => n.Prime ∧ exceptional B ε n) _ (fun _ pr hit => ⟨pr,hit⟩)
  apply prime_bound _ (a:=1) (by decide) (B:=C) c
  filter_upwards [G.eventually (ThetaHardyPrimeShellScales.logs (J:=1) (by decide) ep),
    T.eventually_gt_atTop (bound/ε),eventually_gt_atTop 1] with k logs large k₀
  rw [one_mul,one_mul]
  have sub : window (fun n => n.Prime ∧ exceptional B ε n) (4^k) (4^(k+1))⊆ThetaHardyUniformMeshExceptions.bad k K η := by
    intro n hn
    simp only [window,mem_filter] at hn
    obtain ⟨loc,pr,H,cap,wrong⟩ := hn
    have loc' := mem_Ico.mp loc
    have low : (2^k)^2≤n := by
      have v := (ThetaHardyPrimeShellScales.endpoints 1 k).1
      simp only [one_pow,one_mul] at v
      exact v.ge.trans loc'.1
    obtain ⟨sp,sl,last⟩ := logs n (by simpa using low)
    have lown : (4:ℝ)^k≤n := by exact_mod_cast loc'.1
    have logn := log_le_log (by positivity : 0<(4:ℝ)^k) lown
    change bound/ε<log ((4:ℝ)^k) at large
    have small : L<H := by
      by_contra! h
      have E := ThetaHardyUniformCutoffCells.small h n
      change |weighted H H n|≤bound at E
      linarith only [wrong,E,(div_lt_iff₀ e).mp large,mul_le_mul_of_nonneg_left logn e.le]
    have top : √(n:ℝ)≤2*(2:ℝ)^k := by
      apply (sqrt_le_left (by positivity)).mpr
      have u : (n:ℝ)≤(4:ℝ)^(k+1) := by exact_mod_cast loc'.2.le
      apply u.trans_eq
      rw [pow_succ,show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]]
      ring
    have sz : H≤J*2^k := by
      exact_mod_cast (show (H:ℝ)≤J*(2:ℝ)^k by
        nlinarith only [cap,mul_le_mul_of_nonneg_left top b.le,mul_le_mul_of_nonneg_right jb (pow_nonneg (by norm_num : (0:ℝ)≤2) k)])
    obtain ⟨e₀,ek,lo,hi⟩ := choose_cell j (show J≤H by dsimp [L] at small;omega) sz
    let M := 2^e₀
    have mf : F≤M := by
      by_contra! neg
      have h := Nat.mul_le_mul_left K neg.le
      change H≤K*M at hi
      dsimp [L] at small
      omega
    let q := H/M
    have m : 0<M := pow_pos (by decide) _
    have qk : q≤K := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K m)
    have variation := fits M mf n H lo hi
    have mk : M≤2^k := Nat.pow_le_pow_right (by decide) ek
    have ml := log_le_log (Nat.cast_pos.mpr m : (0:ℝ)<M) (by exact_mod_cast mk : (M:ℝ)≤((2^k:ℕ):ℝ))
    have t : (1+log (M:ℝ))/J≤η*step k := by
      rw [div_eq_inv_mul]
      exact mul_le_mul (by simpa only [one_div] using inv) (by dsimp [step];linarith)
        (by have := log_nonneg (show (1:ℝ)≤M by exact_mod_cast m);linarith) ep.le
    have tri := abs_add_le (weighted H H n-node e₀ q n) (node e₀ q n)
    rw [sub_add_cancel] at tri
    simp only [ThetaHardyUniformMeshExceptions.bad,sample,mem_filter]
    refine ⟨⟨loc,pr⟩,e₀,ek,q,qk,?_⟩
    by_contra! neg
    change |weighted H H n-node e₀ q n|≤(1+log (M:ℝ))/J+1 at variation
    change step k≤log n at sl
    have w := mul_le_mul_of_nonneg_left sl ep.le
    dsimp [η] at neg w last t
    linarith only [wrong,tri,variation,neg,w,last,t]
  exact (mul_le_mul_of_nonneg_right (show ((window _ _ _).card:ℝ)≤(ThetaHardyUniformMeshExceptions.bad k K η).card by exact_mod_cast card_le_card sub)
    (sq_nonneg _)).trans (est k k₀)

end Arxiv.«2501.03234».ThetaHardyUniformCutoffMaximum
#print axioms Arxiv.«2501.03234».ThetaHardyUniformCutoffMaximum.original
