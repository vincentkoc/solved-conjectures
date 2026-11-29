import ThetaHardyProfileContinuation
import ThetaHardyDoublePole
import ThetaHardyPowerCenter

/-! The two profinite units 1 and -1 have quadratic growth of opposite signs on the real axis. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyExceptionalProfiles
open ThetaHardyDirichletProfile ThetaHardyPowerIdentity ThetaHardyPowerFunction ThetaHardyPowerCenter
open ThetaProfiniteUnits ThetaHardyPowerReflection ThetaPoweredHardyBias ThetaHardyDoublePole
open ThetaRowLabelPacking (cap)

lemma coefficient_limit {d : ℝ} (hd : 0<d) :
    Tendsto (fun H => ThetaPoweredHardyBias.coefficient H d) atTop (𝓝 (mark d 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ThetaHardyPowerFunction.uniform hd hε,eventually_ge_atTop 2] with H hh hH
  simpa only [Real.dist_eq,← first_local d hH,abs_sub_comm] using hh 1

theorem quadratic {d : ℝ} (hd : 0<d) (hsmall : d≤1/65536) :
    d⁻¹^2/5184 ≤ mark d 1 ∧ mark d opposite ≤ -(d⁻¹^2/10368) := by
  let t := d⁻¹
  have ht : (65536:ℝ)≤t := by
    change 65536≤d⁻¹
    rw [le_inv_comm₀ (by norm_num) hd]
    norm_num at hsmall ⊢
    exact hsmall
  obtain ⟨L,hpos,hl,hu⟩ := hit (by linarith only [ht] : 0<t/6)
  let J := cap (2*L+1)
  have hJ : 0<J := ThetaRowLabelPacking.cap_pos (by omega)
  have hh := ThetaExtremeHardySigns.cutoff_height hpos
  change (harmonic J:ℝ)≤_ at hh
  have hJpos : 0<(harmonic J:ℝ) := by exact_mod_cast harmonic_pos hJ.ne'
  have dc : d≤depth J := by
    unfold depth
    rw [le_inv_comm₀ hd hJpos]
    change _≤t
    linarith only [hu,hh,ht]
  have hlow := ge_of_tendsto (coefficient_limit hd) ((eventually_ge_atTop J).mono
    (fun H hH => lower_at (L:=L) (by linarith only [ht,hl]) hH hd.le dc))
  have hsq := pow_le_pow_left₀ (by linarith only [ht] : 0≤t/6) hl 2
  have hpoly := mul_nonneg (by linarith only [ht] : 0≤t-65536) (by linarith only [ht] : 0≤t)
  have hr := reflect hd (1:G)
  rw [mul_one] at hr
  have hanc := (ThetaHardyPowerCenter.bounds hd).2
  have hcenter : center d≤1+t := by
    apply hanc.trans
    rw [show 1/(2*d)=t/2 by dsimp [t];field_simp]
    linarith only [ht]
  change t^2/5184 ≤ mark d 1 ∧ mark d opposite ≤ -(t^2/10368)
  constructor <;> nlinarith only [hlow,hsq,hpoly,ht,hr,hcenter]

theorem real_profiles {d : ℝ} (hd : 0<d) (hsmall : d≤1/65536) :
    d⁻¹^2/5184 ≤ (profile 1 (1+(d:ℂ))).re ∧
      (profile opposite (1+(d:ℂ))).re ≤ -(d⁻¹^2/10368) := by
  have e (x : G) : profile x (1+(d:ℂ))=(mark d x:ℝ) := by
    have t := (bridge x (show 1<1+d by linarith)).LSeries_eq
    rw [show (1:ℝ)+d-1=d by ring] at t
    simpa [ThetaHardyDirichletProfile.profile] using t
  simp only [e,Complex.ofReal_re]
  exact (show d⁻¹^2/5184 ≤ mark d 1 ∧ mark d opposite ≤ -(d⁻¹^2/10368) from quadratic hd hsmall)

#print axioms quadratic
#print axioms real_profiles
end Arxiv.«2501.03234».ThetaHardyExceptionalProfiles
