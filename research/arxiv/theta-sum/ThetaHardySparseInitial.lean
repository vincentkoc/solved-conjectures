import ThetaHardySparseCutoffSieve
import ThetaHardyDoubleLogCutoff

/-! The small-prime part of the cumulative square sum for the double logarithmic cutoff. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySparseInitial
open ThetaHardyUniformCutoffMoment (tail keep)
open ThetaHardyDoubleLogCutoff (height)
open ThetaHardyRelativeNormalization (count)
open ThetaRowCorrelations (low)

lemma row_bound (T H p : ℕ) : |tail T H p|≤((H:ℝ)+1)^2 := by
  unfold tail low
  apply (abs_sum_le_sum_abs ..).trans
  have term (d : ℕ) (m : d∈Icc 2 H) : |keep T d/(d:ℝ)*ThetaRowCorrelations.row d (H/d) p|≤(H:ℝ)+1 := by
    have row := ThetaHardyMassVariance.row_abs d (H/d) p
    have h := row.trans (ThetaReciprocalBlocks.harmonic_mono_real (Nat.div_le_self H d))
    have bt : (harmonic H:ℝ)≤(H:ℝ)+1 := by
      have v := harmonic_le_one_add_log H
      linarith only [v,log_le_self (Nat.cast_nonneg (α:=ℝ) H)]
    have coef : |keep T d/(d:ℝ)|≤1 := by
      have lo : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by have := (mem_Icc.mp m).1;omega)
      unfold keep
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) lo).trans_eq (by norm_num)
      · simp
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right coef (abs_nonneg _)).trans (by simpa only [one_mul] using h.trans bt)
  apply (sum_le_sum term).trans
  rw [sum_const,nsmul_eq_mul]
  have c : ((Icc 2 H).card:ℝ)≤(H:ℝ)+1 := by exact_mod_cast (show (Icc 2 H).card≤H+1 by rw [Nat.card_Icc];omega)
  nlinarith only [mul_le_mul_of_nonneg_right c (show 0≤(H:ℝ)+1 by positivity)]

def cost (k : ℕ) := ((2:ℝ)^k+1)*(2*((k:ℝ)+1)+2)^4

theorem initial_bound (k T X : ℕ) (hX : X≤4^(k+1)) :
    (∑ p∈(Nat.primesLE X).filter (fun p => p≤2^k),(tail T (height p) p)^2)≤cost k := by
  let s := (Nat.primesLE X).filter (fun p => p≤2^k)
  have bound (p : ℕ) (m : p∈s) : (tail T (height p) p)^2≤(2*((k:ℝ)+1)+2)^4 := by
    have h := row_bound T (height p) p
    have j : (height p:ℝ)≤2*((k:ℝ)+1)+1 := by exact_mod_cast ThetaHardyDoubleLogCutoff.small ((Nat.mem_primesLE.mp (mem_filter.mp m).1).1.trans hX)
    have power := pow_le_pow_left₀ (by positivity : 0≤(height p:ℝ)+1) (show (height p:ℝ)+1≤2*((k:ℝ)+1)+2 by linarith only [j]) 2
    have sq := pow_le_pow_left₀ (abs_nonneg _) (h.trans power) 2
    simpa only [sq_abs,←pow_mul] using sq
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have incl : s⊆range (2^k+1) := fun p m => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp m).2)
  exact_mod_cast (card_le_card incl).trans_eq (card_range _)

theorem negligible : Tendsto (fun k : ℕ => cost k/count k) atTop (𝓝 0) := by
  have decay := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ)<2)
  have D := decay.const_mul (20736:ℝ)
  rw [mul_zero] at D
  apply squeeze_zero' (Eventually.of_forall fun k => div_nonneg (by unfold cost;positivity) (by unfold count;positivity)) _ D
  filter_upwards [ThetaHardyRelativeNormalization.prime_lower,eventually_ge_atTop 1] with k lower h
  have pos : (0:ℝ)<count k := by
    by_contra! no
    nlinarith only [lower,mul_nonpos_of_nonpos_of_nonneg (by linarith only [no] : 4*count k≤0)
      (show 0≤(k:ℝ)+1 by positivity),pow_pos (by norm_num : (0:ℝ)<4) k]
  have one : (1:ℝ)≤k := by exact_mod_cast h
  have pk := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)
  have a : cost k≤(2*(2:ℝ)^k)*(6*(k:ℝ))^4 := by
    apply mul_le_mul (by linarith only [pk]) (pow_le_pow_left₀ (by positivity) (by linarith only [one]) 4) (by positivity) (by positivity)
  change cost k/count k≤20736*((k:ℝ)^5/(2:ℝ)^k)
  rw [←mul_div_assoc,div_le_div_iff₀ pos (by positivity)]
  have extra := mul_le_mul_of_nonneg_right (show (k:ℝ)+1≤2*k by linarith) (show (0:ℝ)≤count k*(k:ℝ)^4 by positivity)
  have q' := mul_le_mul_of_nonneg_right lower (show (0:ℝ)≤(k:ℝ)^4 by positivity)
  rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 2 k]] at q'
  nlinarith only [mul_le_mul_of_nonneg_right a (show (0:ℝ)≤2^k by positivity),q',extra]

end Arxiv.«2501.03234».ThetaHardySparseInitial
#print axioms Arxiv.«2501.03234».ThetaHardySparseInitial.initial_bound
#print axioms Arxiv.«2501.03234».ThetaHardySparseInitial.negligible
