import ThetaHardyHalfIdentities
import ThetaHardyCoarseScale

/-! Cardinality, reciprocal mass, and height-approximation cost at each fixed square-root cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyModelScales
open ThetaHardyHeightScale ThetaHardyExtremeCutoff ThetaHardyTotalLabelWeight
open ThetaHardyAbsoluteTailMass ThetaHardyBoundaryScales
open ThetaOddHyperbolaCount (scale)

variable {ι : Type*} {l : Filter ι} {p : ι → ℕ}

theorem rates (P : Tendsto p l atTop) {t : ℝ} (ht : 0<t) :
    let H := fun i => cap (p i) t
    Tendsto (fun i => ((labels (H i)).card:ℝ)/(√(p i:ℝ)*log (p i:ℝ))) l (𝓝 (1/(π^2*t))) ∧
    Tendsto (fun i => W (H i)/(log (p i:ℝ))^2) l (𝓝 (1/(4*π^2))) ∧
    Tendsto (fun i => allowance (p i) (H i)/(log (p i:ℝ))^2) l (𝓝 0) := by
  intro H
  obtain ⟨G,r,S⟩ := caps P ht 0
  simp only [Nat.add_zero] at G r S
  have ⟨R,_,_,_⟩ := products P r
  have rs : 1/t≠0 := by positivity
  have counts := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp G).mul S
  have e : (2/π^2)*((1/t)/2)=1/(π^2*t) := by ring
  rw [e] at counts
  have C : Tendsto (fun i => ((labels (H i)).card:ℝ)/(√(p i:ℝ)*log (p i:ℝ))) l (𝓝 (1/(π^2*t))) := by
    apply counts.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    exact div_mul_div_cancel₀ (ThetaHyperbolaDilation.scale_pos hi).ne'
  have lg := S.div R rs
  have eq : ((1/t)/2)/(1/t)=1/2 := by field_simp
  rw [eq] at lg
  have L : Tendsto (fun i => logScale (H i)/log (p i:ℝ)) l (𝓝 (1/2)) := by
    apply lg.congr'
    filter_upwards [P.eventually_gt_atTop 1,G.eventually_gt_atTop 0] with i pi hi
    change (scale (H i)/(√(p i:ℝ)*log (p i:ℝ)))/((H i:ℝ)/√(p i:ℝ))=_
    unfold scale logScale
    have hr : 0<√(p i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hn : (H i:ℝ)≠0 := Nat.cast_ne_zero.mpr hi.ne'
    have lp := log_pos (show (1:ℝ)<p i by exact_mod_cast pi)
    field_simp [hn,hr.ne',lp.ne']
  have w := (ThetaHardyTotalLabelWeight.original.comp G).mul (L.pow 2)
  have v : (1/π^2)*(1/2:ℝ)^2=1/(4*π^2) := by ring
  rw [v] at w
  refine ⟨C,w.congr' ?_,?_⟩
  · filter_upwards [G.eventually_gt_atTop 0] with i hi
    change W (H i)/logScale (H i)^2*(logScale (H i)/log (p i:ℝ))^2=_
    rw [div_pow,←mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (ThetaHardyTotalLabelWeight.log_pos hi).ne')]
  · have A := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp P
    have T := Real.tendsto_sqrt_atTop.comp A
    have loglim := Real.tendsto_log_atTop.comp A
    have rt : Tendsto (fun i => ((p i).sqrt:ℝ)/√(p i:ℝ)) l (𝓝 1) := by
      simpa only [Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using (tendsto_nat_floor_div_atTop (R:=ℝ)).comp T
    have Z := (C.mul ((rt.const_mul 4).add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop T))).div_atTop loglim
    apply Z.congr'
    filter_upwards [P.eventually_gt_atTop 1] with i pi
    have root : 0<√(p i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have lp := Real.log_pos (show (1:ℝ)<p i by exact_mod_cast pi)
    change (((labels (H i)).card:ℝ)/(√(p i:ℝ)*log (p i:ℝ)))*(4*(((p i).sqrt:ℝ)/√(p i:ℝ))+2/√(p i:ℝ))/log (p i:ℝ)=_
    unfold allowance cost
    push_cast
    rw [←mul_div_assoc,←add_div]
    field_simp [root.ne',lp.ne',Nat.cast_ne_zero.mpr (show p i≠0 by omega)]
    nlinarith only [sq_sqrt (Nat.cast_nonneg (p i))]


end Arxiv.«2501.03234».ThetaHardyModelScales
#print axioms Arxiv.«2501.03234».ThetaHardyModelScales.rates
