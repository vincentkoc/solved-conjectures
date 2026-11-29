import ThetaHardySparseModels
import ThetaHardyEndpointRiskFloor
import ThetaHardyLatticeConsistency
import ThetaHardyLatticePrimes

/-! A positive lower bound for the classwise prime mean square whenever the moment lattice is sparse. -/
noncomputable section
open Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardySpacingRisk
open ThetaHardyDegreeSpacing ThetaHardyBinomialResidual ThetaHardyBinomialCutoffs ThetaHardyBinomialSamples
open ThetaHardyEndpointDenominators ThetaHardyMellinPrimeEndpoint ThetaNaturalPrimeMeans ThetaDyadicLaw
open ThetaProfiniteUnits ThetaHardyEndpointRiskFloor ThetaHardyEndpointRows

def risk (q r k : ℕ) (d : ℝ) := limUnder atTop (progressionMean q r (fun p => discrepancy k d p^2))

theorem formula (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    (k : ℕ) {d : ℝ} (hd : 0<d) :
    Tendsto (progressionMean q r (fun p => discrepancy k d p^2)) atTop (𝓝 (risk q r k d)) ∧
      risk q r k d=q.totient*‖mask q r (endpoint-predictor k hd)‖^2 := by
  obtain ⟨_,_,h⟩ := fourth hAP hd k
  have L := ThetaRepresentedPrimeRisk.limit hAP hq hr hu (ThetaHardyBinomialResidual.represents hd k) h
  have eq : risk q r k d=q.totient*‖mask q r (endpoint-predictor k hd)‖^2 := L.limUnder_eq
  exact ⟨eq.symm ▸ L,eq⟩

theorem lower (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {δ : ℝ} (hδ : 0<δ) : ∃ c : ℝ,0<c ∧ ∀ {k : ℕ},0<k → ∀ {d : ℝ},0<d →
      δ≤ spacing k d → c≤risk q r k d := by
  obtain ⟨B,_,H⟩ := ThetaHardySparseModels.total hδ
  have mp := ThetaHardyEndpointRiskFloor.mass hAP hq hr hu B
  refine ⟨q.totient*haar.real (outside q r B),mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) mp,?_⟩
  intro k hk d hd hs
  have lp : 0<log ((k:ℝ)+1) := log_pos (by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)])
  have h := H hk ((le_div_iff₀ lp).mp hs)
  have b : ∀ᵐ x ∂haar,predictor k hd x≤B := by
    filter_upwards [predictor_ae k hd] with x hx
    rw [hx]
    exact (le_abs_self _).trans (h x)
  rw [(formula hAP hq hr hu k hd).2]
  exact mul_le_mul_of_nonneg_left (cost q r B _ b) (Nat.cast_nonneg _)

theorem iff_spacing (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {ι : Type*} {l : Filter ι} {k : ι → ℕ} {d : ι → ℝ} (hk : ∀ i,0<k i) (hd : ∀ i,0<d i) :
    Tendsto (fun i => risk q r (k i) (d i)) l (𝓝 0) ↔
    Tendsto (fun i => spacing (k i) (d i)) l (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨c,hc,H⟩ := lower hAP hq hr hu he
    filter_upwards [h.eventually_lt_const hc] with i hi
    have lp : 0<log ((k i:ℝ)+1) := log_pos (by linarith only [(Nat.cast_pos.mpr (hk i) : (0:ℝ)<k i)])
    have nn : 0≤ spacing (k i) (d i) := div_nonneg (hd i).le lp.le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
    exact lt_of_not_ge (fun hs => (not_le_of_gt hi) (H (hk i) (hd i) hs))
  · intro h
    have T := (ThetaHardyLatticeConsistency.suffices_for_recovery hd hk h).sub_const endpoint |>.norm
    simp only [sub_self,norm_zero] at T
    have M : Tendsto (fun i => ‖mask q r (endpoint-predictor (k i) (hd i))‖) l (𝓝 0) := by
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (norm_mask q r _).trans_eq (norm_sub_rev ..)) T
    have R := (M.pow 2).const_mul (q.totient:ℝ)
    simpa only [←(formula hAP hq hr hu _ _).2,zero_pow (by decide : 2≠0),mul_zero] using R

#print axioms formula
#print axioms lower
#print axioms iff_spacing
end Arxiv.«2501.03234».ThetaHardySpacingRisk
