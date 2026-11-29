import ThetaHardyAbelBoundary
import ThetaPrimeResidualLaw

/-! Identification of the L² Mellin endpoint with the centered residual of the original theta sum. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
open scoped ENNReal
namespace Arxiv.«2501.03234».ThetaHardyEndpointIdentification
open ThetaHardyEndpointRows ThetaHardyEndpointNumerators ThetaHardyEndpointDenominators
open ThetaRowCorrelations ThetaProfiniteUnits ThetaPeriodMeans ThetaPrimeLaw ThetaPrimeTailTransfer
open ThetaReciprocalBlocks ThetaReciprocalInversion ThetaPrimeMeanSquare ThetaCharacterCoefficient
open ThetaCharacterPrimeMeans ThetaDiagonalConstant ThetaConditionalRows

def asL1 (f : H) : G →₁[haar] ℝ :=
  ((Lp.memLp f).mono_exponent (show (1:ℝ≥0∞) ≤ 2 by norm_num)).toLp _
lemma asL1_ae (f : H) : (fun x => asL1 f x) =ᵐ[haar] f := MemLp.coeFn_toLp _

lemma integral_abs_le (f : H) : (∫ x, |f x| ∂haar) ≤ ‖f‖ := by
  have e : (∫ x, |f x| ∂haar)=‖asL1 f‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [asL1_ae f] with x hx
    rw [hx,Real.norm_eq_abs]
  rw [e,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (asL1_ae f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f))

theorem sections_ae (T : ℕ) (K : ℕ → ℕ) (a : ℕ → ℝ) :
    (fun x => sections T K a x)=ᵐ[haar] ThetaProfiniteUnits.cylinder T (low T K a) := by
  let A b := (a b/b) • term b (K b)
  filter_upwards [Lp.coeFn_fun_finsetSum (Icc 2 T) A,
    (eventually_all_finset (Icc 2 T)).mpr (fun b _ => (Lp.coeFn_smul (a b/b) (term b (K b))).and (lift_ae b (row b (K b))))] with x hx hs
  change (∑ b∈Icc 2 T,A b) x=_
  rw [hx]
  apply sum_congr rfl
  intro b hb
  obtain ⟨h,ht⟩ := hs b hb
  change A b x=(a b/b)*term b (K b) x at h
  rw [h,show term b (K b) x=ThetaProfiniteUnits.cylinder b (row b (K b)) x from ht]
  rw [cylinder_lift (mem_Icc.mp hb).2 (onMod_lift (Nat.dvd_factorial (by have := (mem_Icc.mp hb).1;omega) le_rfl) (row_onMod b (K b)))]
  rfl

def scale : ℝ := 8/π^2
def original (p : ℕ) := residual p-diagonalConstant
def periodic (T V n : ℕ) := scale*model T V n
def approximation (T V : ℕ) : H := scale • sections T (coneWindow (coneWidth V)) (commonWeight (2*V^52))

lemma per (T V : ℕ) : OnMod T.factorial (periodic T V) := by
  intro n
  have h := residualModel_periodic T V n
  unfold residualModel at h
  exact add_left_cancel h

lemma approximation_ae (T V : ℕ) : (fun x => approximation T V x)=ᵐ[haar] ThetaProfiniteUnits.cylinder T (periodic T V) := by
  filter_upwards [Lp.coeFn_smul scale (sections T (coneWindow (coneWidth V)) (commonWeight (2*V^52))),
    sections_ae T (coneWindow (coneWidth V)) (commonWeight (2*V^52))] with x hs he
  change _=scale*ThetaProfiniteUnits.cylinder T (model T V) x
  rw [show approximation T V x=scale*sections T (coneWindow (coneWidth V)) (commonWeight (2*V^52)) x from hs,he]
  rfl

lemma approximation_limit (T : ℕ) : Tendsto (approximation T) atTop (𝓝 (whole T)) := by
  have h : Tendsto (fun V => sections T (coneWindow (coneWidth V)) (commonWeight (2*V^52))) atTop
      (𝓝 (∑ b ∈ Icc 2 T, ((π^2/8)/(b:ℝ)) • full b)) := by
    apply tendsto_finsetSum
    intro b hb
    have bp := (mem_Icc.mp hb).1
    exact ((commonWeight_limit (by omega : 0 < b)).div_const _).smul ((tendsto_full bp).comp (window_limit bp))
  have hs := h.const_smul scale
  have e : scale • (∑ b ∈ Icc 2 T,((π^2/8)/(b:ℝ)) • full b)=whole T := by
    rw [smul_sum,whole]
    apply sum_congr rfl
    intro b _
    rw [smul_smul]
    congr 1
    unfold scale
    field_simp [Real.pi_ne_zero]
  rwa [e] at hs

theorem represents : Represents original (asL1 endpoint) := by
  intro ε he
  have hp := half_pos he
  obtain ⟨T,hT,h⟩ := ((Metric.tendsto_nhds.mp endpoint_limit _ hp).and (residual_models_approximate he)).exists
  obtain ⟨V,hV,hX⟩ := ((Metric.tendsto_nhds.mp (approximation_limit T) _ hp).and h).exists
  refine ⟨T,periodic T V,per T V,?_,?_⟩
  · have e (p : ℕ) : original p-periodic T V p=residual p-residualModel T V p := by
      unfold original periodic scale residualModel
      ring
    simpa only [e] using hX
  · have e : (∫ x,|asL1 endpoint x-ThetaProfiniteUnits.cylinder T (periodic T V) x| ∂haar)=
        ∫ x,|(endpoint-approximation T V) x| ∂haar := by
      apply integral_congr_ae
      filter_upwards [asL1_ae endpoint,approximation_ae T V,Lp.coeFn_sub endpoint (approximation T V)] with x he ha hs
      rw [hs,Pi.sub_apply,he,ha]
    rw [e]
    apply (integral_abs_le _).trans
    have n := norm_sub_le_norm_sub_add_norm_sub endpoint (whole T) (approximation T V)
    rw [norm_sub_rev endpoint (whole T),norm_sub_rev (whole T) (approximation T V)] at n
    rw [dist_eq_norm] at hT hV
    linarith only [n,hT,hV]

#print axioms approximation_limit
#print axioms represents
end Arxiv.«2501.03234».ThetaHardyEndpointIdentification
