import ThetaHardyRelativeMeshTransfer
import ThetaHardyRelativeNormalization

/-! The exceptional proportion for an arbitrary large cutoff has a bound tending to zero with the starting scale. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRelativeCutoffCount
open ThetaHardyLabelMoment (weighted)
open ThetaHardyRelativeNormalization (count)
open ThetaHardyRelativeMeshEnergy (sample factor)
open ThetaHardyRelativeMeshWeights (endpoint)
open ThetaHardyRelativeMeshExceptions (bad)
open ThetaHardyUniformPrimeShell (sieve)
open ThetaPrimeDensity (primeSet)
open ThetaHardyPrimeExceptionFilter (mem)

def exceptional (B ε : ℝ) (L p : ℕ) := ∃ H : ℕ,L≤H ∧ (H:ℝ)≤B*√(p:ℝ) ∧ ε*(1+log (H:ℝ))≤|weighted H H p|

lemma index_grows : Tendsto (Nat.log 4) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (4^j)] with n le
  exact (Nat.le_log_iff_pow_le (by decide : 1<4) (by have := pow_pos (by decide : 0<4) j;omega)).mpr le

theorem original {ε B : ℝ} (ep : 0<ε) (b : 0<B) : ∃ A : ℝ,0<A ∧ ∀ J : ℕ,0<J → ∃ L : ℕ,∀ᶠ X : ℕ in atTop,
    ((primeSet (exceptional B ε L) X).card:ℝ)/Nat.primeCounting X≤A*(1/(J:ℝ)+1/((Nat.log 4 X:ℝ)+1)) := by
  classical
  obtain ⟨K,η,e,transfer⟩ := ThetaHardyRelativeMeshTransfer.original ep b
  obtain ⟨C,c,estimate⟩ := ThetaHardyRelativeMeshExceptions.original K e
  obtain ⟨D,d,norm⟩ := ThetaHardyRelativeNormalization.original
  let A := C*D+8+16*C+1
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro J pos
  obtain ⟨L,test⟩ := transfer J
  refine ⟨L,?_⟩
  filter_upwards [index_grows.eventually norm,index_grows.eventually_ge_atTop 2,eventually_gt_atTop 0] with X g large nonzero
  let k := Nat.log 4 X
  have lo := Nat.pow_log_le_self 4 nonzero.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<4) X
  have incl : primeSet (exceptional B ε L) X⊆Icc 1 (sieve k) ∪ bad k J K η := by
    intro p hit
    obtain ⟨le,pr,H,lim,cap,err⟩ := mem.mp hit
    by_cases z : p≤ sieve k
    · exact mem_union_left _ (mem_Icc.mpr ⟨pr.pos,z⟩)
    · apply mem_union_right _ (test (H:=H) _ lim cap err)
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le.trans hi.le,pr⟩,lt_of_not_ge z⟩
  have card := (card_le_card incl).trans (card_union_le ..)
  rw [Nat.card_Icc] at card
  have sum : ((primeSet (exceptional B ε L) X).card:ℝ)≤(sieve k:ℝ)+(bad k J K η).card := by
    exact_mod_cast (by omega : (primeSet (exceptional B ε L) X).card≤ sieve k+(bad k J K η).card)
  obtain ⟨pc,f,m,sm⟩ := g
  change 0<count k at pc
  have pi : count k≤Nat.primeCounting X := by unfold count;exact_mod_cast Nat.monotone_primeCounting lo
  let u := (1:ℝ)/J
  let v := (1:ℝ)/((k:ℝ)+1)
  have u₀ : 0≤u := by dsimp [u];positivity
  have v₀ : 0≤v := by dsimp [v];positivity
  have fx : factor k/(J:ℝ)≤D*count k*u := by simpa only [u,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_right f u₀
  have mx : endpoint k≤4*count k*v := by simpa only [v,div_eq_mul_inv,one_mul] using m
  have sx : (sieve k:ℝ)≤4*count k*v := by simpa only [v,div_eq_mul_inv,one_mul] using sm
  have est := estimate k J large pos
  have M := mul_le_mul_of_nonneg_left (add_le_add fx (mul_le_mul_of_nonneg_left mx (by norm_num : (0:ℝ)≤4))) c
  change _≤A*(u+v)
  rw [div_le_iff₀ (pc.trans_le pi)]
  apply le_trans _ (mul_le_mul_of_nonneg_left pi (by dsimp [A];positivity : 0≤A*(u+v)))
  dsimp only [A]
  nlinarith only [sum,est,M,sx,mul_nonneg (mul_nonneg c d.le) (mul_nonneg pc.le v₀),
    mul_nonneg c (mul_nonneg pc.le u₀),mul_nonneg pc.le u₀,mul_nonneg pc.le v₀]

end Arxiv.«2501.03234».ThetaHardyRelativeCutoffCount
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeCutoffCount.original
