import ThetaHardySparseInitial
import ThetaNaturalPrimeMeans

/-! A power-saving mean-square denominator tail at the moving double-logarithmic product cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparsePrimeTail
open ThetaHardyRelativeNormalization (count)
open ThetaHardyRelativeMeshEnergy (factor)
open ThetaHardyUniformPrimeShell (sieve)
open ThetaHardyDoubleLogCutoff (height choices)
open ThetaHardySparseInitial (cost)
open ThetaHardyUniformCutoffMoment (tail)
open ThetaRowCorrelations (denominatorWeight)
open ThetaNaturalPrimeMeans (primeMean)

theorem original : ∃ C : ℝ,0<C ∧ ∀ T : ℕ,0<T → ∀ᶠ X : ℕ in atTop,
    primeMean (fun p => (tail T (height p) p)^2) X≤C*(1/denominatorWeight T)^2 := by
  classical
  obtain ⟨C,c,band⟩ := ThetaHardySparseCutoffSieve.original
  obtain ⟨D,d,norm⟩ := ThetaHardyRelativeNormalization.original
  refine ⟨1+3*C*D,by positivity,?_⟩
  intro T pos
  let w := (1/denominatorWeight T)^2
  have wp : 0<w := sq_pos_of_pos (one_div_pos.mpr (rpow_pos_of_pos (Nat.cast_pos.mpr pos) _))
  have L := ThetaHardyRelativeCutoffCount.index_grows
  have small := ThetaHardySparseInitial.negligible.eventually_lt_const wp
  filter_upwards [L.eventually norm,L.eventually small,L.eventually ThetaHardyDoubleLogCutoff.below_sieve,
    L.eventually_ge_atTop 2,eventually_gt_atTop 0] with X norm initial fits big nonzero
  let k := Nat.log 4 X
  let s := (Nat.primesLE X).filter fun p => ¬p≤2^k
  have lo := Nat.pow_log_le_self 4 nonzero.ne'
  have hi := (Nat.lt_pow_succ_log_self (by decide : 1<4) X).le
  have prime (p : ℕ) (m : p∈s) : p.Prime ∧ sieve k<p ∧ p≤(sieve k)^64 := by
    obtain ⟨mem,gt⟩ := mem_filter.mp m
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mem
    have sm : sieve k≤2^k := Nat.pow_le_pow_right (by decide) (by dsimp only [k] at *;omega : k/32+1≤k)
    exact ⟨pr,sm.trans_lt (lt_of_not_ge gt),le.trans (hi.trans (ThetaHardyUniformPrimeShell.bound k).2.1)⟩
  have family (p : ℕ) (m : p∈s) : height p∈choices k := by
    obtain ⟨mem,gt⟩ := mem_filter.mp m
    exact ThetaHardyDoubleLogCutoff.inside (by change 2≤k at big;omega) (le_of_lt (lt_of_not_ge gt))
      ((Nat.mem_primesLE.mp mem).1.trans hi)
  have main := band (ThetaHardyUniformPrimeShell.bound k).1 pos s (choices k) height prime fits family
  rw [ThetaHardyDoubleLogCutoff.count] at main
  change (∑ p∈s,(tail T (height p) p)^2)≤3*C*w*factor k at main
  have plus := ThetaHardySparseInitial.initial_bound k T X hi
  obtain ⟨positive,f,_,_⟩ := norm
  have N : count k≤(Nat.primeCounting X:ℝ) := by unfold count;exact_mod_cast Nat.monotone_primeCounting lo
  have a := (div_lt_iff₀ positive).mp initial
  have step := mul_le_mul_of_nonneg_left f (show 0≤3*C*w by positivity)
  have u := add_le_add plus main
  rw [sum_filter_add_sum_filter_not] at u
  unfold primeMean
  change _≤(1+3*C*D)*w
  rw [div_le_iff₀ (positive.trans_le N)]
  apply le_trans _ (mul_le_mul_of_nonneg_left N (by positivity : 0≤(1+3*C*D)*w))
  change cost k<w*count k at a
  change factor k≤D*count k at f
  nlinarith only [u,a,step]

end Arxiv.«2501.03234».ThetaHardySparsePrimeTail
#print axioms Arxiv.«2501.03234».ThetaHardySparsePrimeTail.original
