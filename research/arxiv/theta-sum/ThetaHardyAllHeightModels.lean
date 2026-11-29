import ThetaHardyAllHeightCharge
import ThetaHardyPrimeSignModels

/-! Arithmetic polarity and reciprocal-weight averages balance at every fixed positive height. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyAllHeightModels
open ThetaHardyFullCharge ThetaHardyMovingCharge ThetaHardyPrimeExceptionFilter ThetaHardyHeightScale
open ThetaHardyPredictionPolarity ThetaHardyQuarterLabels ThetaHardySignedLabelWeight
open ThetaHardyTotalLabelWeight ThetaPrimitiveLayerMass ThetaHardyExtremeCutoff ThetaPrimeDensity

theorem outside {t ε : ℝ} (ht : 0<t) (he : 0<ε) : ∀ᶠ n in primes,¬exceptional t ε n := by
  change thin (fun n => ¬¬exceptional t ε n)
  exact mono (ThetaHardyAllHeightCharge.original ht he) (fun _ _ h => Classical.not_not.mp h)

theorem limits {t : ℝ} (ht : 0<t) :
    Tendsto (fun p : ℕ => countCharge p (cap p t)/(√(p:ℝ)*log p)) primes (𝓝 0) ∧
    Tendsto (fun p : ℕ => massCharge p (cap p t)/(log p)^2) primes (𝓝 0) := by
  apply And.intro <;> apply Metric.tendsto_nhds.mpr <;> intro ε he
  all_goals
    filter_upwards [outside ht he,top.eventually_gt_atTop 1] with p go ph
    change 1<p at ph
    have lp := log_pos (show (1:ℝ)<p by exact_mod_cast ph)
    have rt := sqrt_pos.mpr (Nat.cast_pos.mpr (show 0<p by omega) : 0<(p:ℝ))
    have cnt := lt_of_not_ge (fun e => go (Or.inl e))
    have mass := lt_of_not_ge (fun e => go (Or.inr e))
    simp only [Real.dist_eq,sub_zero,abs_div]
  · rw [abs_of_pos (mul_pos rt lp),div_lt_iff₀ (mul_pos rt lp)]
    exact cnt.trans_eq (mul_assoc ..)
  · rw [abs_of_pos (sq_pos_of_pos lp),div_lt_iff₀ (sq_pos_of_pos lp)]
    exact mass

theorem models {t : ℝ} (ht : 0<t) (neg : Bool) :
    Tendsto (fun p : ℕ => ((selected p (cap p t) neg).card:ℝ)/(√(p:ℝ)*log p)) primes (𝓝 (1/(2*π^2*t))) ∧
    Tendsto (fun p : ℕ => mass (indicator p neg) (cap p t)/(log p)^2) primes (𝓝 (1/(8*π^2))) := by
  obtain ⟨C,W,_⟩ := ThetaHardyModelScales.rates top (show 0<t by linarith)
  obtain ⟨a,b⟩ := limits ht
  have cnt := (C.add (a.const_mul (signValue neg))).div_const 2
  have ms := (W.add (b.const_mul (signValue neg))).div_const 2
  simp only [mul_zero,add_zero] at cnt ms
  rw [show 1/(π^2*t)/2=1/(2*π^2*t) by ring] at cnt
  rw [show 1/(4*π^2)/2=1/(8*π^2) by ring] at ms
  obtain ⟨G,r,_⟩ := caps top ht 0
  simp only [Nat.add_zero] at r
  have tiny := (ThetaHardyBoundaryScales.products top r).2.2.1
  have small : ∀ᶠ p in primes,cap p t<p := by
    filter_upwards [odd,tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with p pr v
    change (cap p t:ℝ)/p<1 at v
    rw [div_lt_iff₀ (Nat.cast_pos.mpr pr.1.pos),one_mul] at v
    exact_mod_cast v
  constructor
  · apply cnt.congr'
    filter_upwards [odd,small] with p pr less
    have E := ThetaHardyHalfIdentities.count pr.1 less neg
    change (((labels (cap p t)).card:ℝ)/(√(p:ℝ)*log p)+signValue neg*(countCharge p (cap p t)/(√(p:ℝ)*log p)))/2=_
    rw [←mul_div_assoc,←add_div,←E]
    ring
  · apply ms.congr'
    filter_upwards [odd,small] with p pr less
    have E := ThetaHardyHalfIdentities.mass_eq pr.1 less neg
    change (ThetaHardyTotalLabelWeight.W (cap p t)/(log p)^2+signValue neg*(massCharge p (cap p t)/(log p)^2))/2=_
    rw [←mul_div_assoc,←add_div,←E]
    ring


end Arxiv.«2501.03234».ThetaHardyAllHeightModels
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightModels.models
