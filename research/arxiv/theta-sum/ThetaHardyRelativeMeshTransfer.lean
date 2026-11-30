import ThetaHardyRelativeMeshExceptions
import ThetaHardyUniformCutoffMaximum

/-! A large relative error in an arbitrary distant cutoff forces a large weighted mesh node. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyRelativeMeshTransfer
open ThetaHardyRelativeMeshEnergy (sample)
open ThetaHardyRelativeMeshExceptions (bad)
open ThetaHardyUniformMeshEnergy (node)
open ThetaHardyLabelMoment (weighted)

theorem original {ε B : ℝ} (ep : 0<ε) (b : 0<B) : ∃ K : ℕ,∃ η : ℝ,0<η ∧
    ∀ J : ℕ,∃ L : ℕ,∀ {k p H : ℕ},p∈sample k → L≤H → (H:ℝ)≤B*√(p:ℝ) →
      ε*(1+log (H:ℝ))≤|weighted H H p| → p∈bad k J K η := by
  let d := ε/4
  have dp : 0<d := by dsimp [d];positivity
  let c := min (1:ℝ) (log 2)
  have cp : 0<c := lt_min (by norm_num) (log_pos (by norm_num))
  obtain ⟨m,size⟩ := exists_nat_gt (max (1/d) (2*B))
  have im := (le_max_left ..).trans_lt size
  have mpos : 0< m := by exact_mod_cast (one_div_pos.mpr dp).trans im
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mpos
  have inv : (1:ℝ)/m≤d := (div_le_iff₀ mr).mpr (by linarith only [(div_lt_iff₀ dp).mp im])
  let K := 2*m
  refine ⟨K,d*c,mul_pos dp cp,?_⟩
  intro J
  obtain ⟨F,fit⟩ := eventually_atTop.mp (ThetaHardySignedTailMesh.centered m K mpos)
  have grow := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (1/d)
  obtain ⟨S,large⟩ := eventually_atTop.mp grow
  refine ⟨max S (K*(F+2^J)+m+1),?_⟩
  intro k p H pm low cap err
  have sizeH := le_of_max_le_right low
  have bot : m≤H := by omega
  have pr := Nat.mem_primesLE.mp (mem_filter.mp pm).1
  have top : √(p:ℝ)≤2*(2:ℝ)^k := by
    apply (sqrt_le_left (by positivity)).mpr
    apply (show (p:ℝ)≤(4:ℝ)^(k+1) by exact_mod_cast pr.1).trans_eq
    rw [pow_succ,show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]]
    ring
  have sz : H≤ m*2^k := by
    exact_mod_cast (show (H:ℝ)≤ m*(2:ℝ)^k by
      nlinarith only [cap,mul_le_mul_of_nonneg_left top b.le,mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans size.le) (pow_nonneg (by norm_num : (0:ℝ)≤2) k)])
  obtain ⟨j,jk,lo,hi⟩ := ThetaHardyUniformCutoffCells.choose_cell mpos bot sz
  let M := 2^j
  have positive : 0<M := pow_pos (by decide) _
  have lower : F+2^J<M := by
    by_contra! h
    have := Nat.mul_le_mul_left K h
    change H≤K*M at hi
    omega
  have jj : J≤j := by
    by_contra! h
    have h' : M≤2^J := Nat.pow_le_pow_right (by decide) h.le
    omega
  have mh : M≤H := (Nat.le_mul_of_pos_left M mpos).trans lo
  have lm := log_le_log (Nat.cast_pos.mpr positive : (0:ℝ)<M) (by exact_mod_cast mh : (M:ℝ)≤H)
  have ln := log_nonneg (show (1:ℝ)≤M by exact_mod_cast positive)
  have logH := large H (le_of_max_le_left low)
  change 1/d<log (H:ℝ) at logH
  have a : 1<d*(1+log (H:ℝ)) := by linarith only [(div_lt_iff₀ dp).mp logH,dp]
  have v := fit M ((Nat.le_add_right F _).trans lower.le) p H lo hi
  have qk : H/M≤K := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K positive)
  classical
  apply ThetaHardyRelativeMeshExceptions.mem_bad.mpr
  refine ⟨pm,j,mem_Ico.mpr ⟨jj,Nat.lt_succ_iff.mpr jk⟩,H/M,qk,?_⟩
  have var : (1+log (M:ℝ))/m≤d*(1+log (H:ℝ)) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul (by simpa only [one_div] using inv) (by linarith only [lm]) (by linarith only [ln]) dp.le
  have u : c*((j:ℝ)+1)≤1+log (M:ℝ) := by
    dsimp only [M]
    push_cast
    rw [log_pow]
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (log 2)) (Nat.cast_nonneg (α:=ℝ) j),min_le_left (1:ℝ) (log 2)]
  have tri := abs_add_le (weighted H H p-node j (H/M) p) (node j (H/M) p)
  rw [sub_add_cancel] at tri
  change |weighted H H p-node j (H/M) p|≤(1+log (M:ℝ))/m+1 at v
  have prod := mul_le_mul_of_nonneg_left (u.trans (show 1+log (M:ℝ)≤1+log (H:ℝ) by linarith only [lm])) dp.le
  dsimp only [d] at prod a var ⊢
  linarith only [prod,tri,v,var,a,err]

end Arxiv.«2501.03234».ThetaHardyRelativeMeshTransfer
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMeshTransfer.original
