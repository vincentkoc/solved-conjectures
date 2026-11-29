import ThetaHardyLatticePartialSums
import ThetaHardyLatticeSlope
import ThetaHardyBinomialSamples

/-! Almost every Haar unit admits full-sequence power-rate recovery from one fixed lattice of moments. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyLatticeAlmostSure
open ThetaHardyLatticePartialSums ThetaHardyProfileMajorants ThetaHardyBinomialWeights
open ThetaHardyEndpointPowerSaving ThetaHardyEndpointDenominators ThetaProfiniteUnits
open ThetaHardyBinomialCutoffs ThetaHardyBinomialSamples ThetaHardyMellinKernel

lemma finite {d t B : ℝ} (hd : 0<d) (hB : 0<B) (k N : ℕ) (x : G)
    (hs : Summable (fun n => envelope (-t) n x))
    (hb : ∀ n,step (k+1) d (n+1)≤B*(k:ℝ)^(-(t/d))*frequency n^(-1+t)) :
    |∑ n∈range N,step (k+1) d (n+1)*remainder n x|≤
      B*(k:ℝ)^(-(t/d))*∑' n,envelope (-t) n x := by
  have pos : 0≤B*(k:ℝ)^(-(t/d)) := by positivity
  calc _ ≤ ∑ n∈range N,|step (k+1) d (n+1)*remainder n x| := abs_sum_le_sum_abs ..
       _ ≤ ∑ n∈range N,(B*(k:ℝ)^(-(t/d)))*envelope (-t) n x := by
         apply sum_le_sum
         intro n _
         rw [abs_mul,abs_of_nonneg (step_nonneg hd.le (Nat.succ_pos n) _)]
         simpa only [envelope,frequency,sub_neg_eq_add,mul_assoc] using
           mul_le_mul_of_nonneg_right (hb n) (abs_nonneg (remainder n x))
       _ ≤ _ := by
         rw [←mul_sum]
         exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _ => by unfold envelope;positivity)) pos

theorem rate {d t : ℝ} (hd : 0<d) (ht : 0<t) (hlt : t<saving) :
    ∀ᵐ x ∂haar,∃ L : ℝ,0≤L ∧ ∀ k : ℕ,0<k →
      |model (k+1) d x-endpoint x|≤L*(k:ℝ)^(-(t/d)) := by
  obtain ⟨B,hB,hb⟩ := ThetaHardyLatticeSlope.saving hd ht
  have at_k (k : ℕ) : ∀ᵐ x ∂haar,Summable (fun n => envelope (-t) n x) → 0<k →
      |model (k+1) d x-endpoint x|≤(B*(∑' n,envelope (-t) n x))*(k:ℝ)^(-(t/d)) := by
    obtain ⟨ns,_,limit⟩ := (tendstoInMeasure_of_tendsto_Lp
      (convergence (Nat.succ_pos k) hd)).exists_seq_tendsto_ae
    filter_upwards [limit,ae_all_iff.mpr (pointwise (k+1) d),predictor_ae (k+1) hd,
      Lp.coeFn_sub (predictor (k+1) hd) endpoint] with x hl hp hm he
    intro hs hk
    have bound := le_of_tendsto' hl.abs (fun i => (hp (ns i)) ▸ finite hd hB k (ns i) x hs (hb hk))
    simpa only [he,Pi.sub_apply,hm,mul_right_comm B] using bound
  filter_upwards [fixed (a:= -t) (by linarith),ae_all_iff.mpr at_k] with x hx hk
  refine ⟨B*(∑' n,envelope (-t) n x),mul_nonneg hB.le (tsum_nonneg (fun n => ?_)),fun k => hk k hx⟩
  unfold envelope
  positivity

theorem recovers {d : ℝ} (hd : 0<d) :
    ∀ᵐ x ∂haar,Tendsto (fun k => model k d x) atTop (𝓝 (endpoint x)) := by
  have a : 0<saving := by norm_num [saving]
  filter_upwards [rate hd (half_pos a) (half_lt_self a)] with x hx
  obtain ⟨L,hL,H⟩ := hx
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_gt_atTop 0).mono (fun k hk => H k hk))
    (by simpa only [Function.comp_apply,mul_zero] using
      (tendsto_rpow_neg_atTop (div_pos (half_pos a) hd)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)) |>.const_mul L)

#print axioms rate
#print axioms recovers
end Arxiv.«2501.03234».ThetaHardyLatticeAlmostSure
