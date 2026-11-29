import ThetaHardyAllHeightMass
import ThetaHardyAllHeightSigns
import ThetaHardyAllHeightModels
import ThetaHardyPrimeSignBalance

/-! Count and absolute-mass balance, prime exceptions, and signed Pareto laws at every positive square-root height. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyAllHeightBalance
open ThetaHardyPrimeExceptionFilter ThetaHardySignedTailMass ThetaHardyLargeRowMass ThetaHardyBoundarySignCounts
open ThetaHardySignedTailCounts ThetaHardyThresholdSandwich ThetaPrimeDensity
open ThetaHardyPredictionPolarity ThetaHardyHeightScale
open ThetaHardyPrimeSignBalance (contribution massFraction signed_parts unbalanced)

theorem counts {t : ℝ} (ht : 0<t) (neg : Bool) :
    Tendsto (fun p : ℕ => ((aboveSign p (t*√(p:ℝ)) neg).card:ℝ)/(√(p:ℝ)*log p)) primes (𝓝 (1/(2*π^2*t))) := by
  have predicted := (ThetaHardyAllHeightModels.models ht neg).1
  have err := ThetaHardyAllHeightSigns.error odd top ht neg
  have h := err.add predicted
  rw [zero_add] at h
  apply h.congr
  intro p
  change (((aboveSign p (t*√(p:ℝ)) neg).card:ℝ)-(selected p (cap p t) neg).card)/(√(p:ℝ)*log p)+
      ((selected p (cap p t) neg).card:ℝ)/(√(p:ℝ)*log p)=_
  rw [←add_div,sub_add_cancel]

theorem limits {t : ℝ} (ht : 0<t) (neg : Bool) :
    Tendsto (fun p : ℕ => fraction p (t*√(p:ℝ)) neg) primes (𝓝 (1/2)) ∧
    Tendsto (fun p : ℕ => massFraction p (t*√(p:ℝ)) neg) primes (𝓝 (1/2)) := by
  have z : (1:ℝ)/(π^2*t)≠0 := by
    have : 0<t := by linarith
    positivity
  have c := (counts ht neg).div (ThetaHardyAllHeightTails.original odd top ht) z
  have m := (ThetaHardyAllHeightMass.signed ht neg).div (ThetaHardyAllHeightMass.original odd top ht)
    (by positivity : (1:ℝ)/(4*π^2)≠0)
  have tpos : 0<t := by linarith
  rw [show 1/(2*π^2*t)/(1/(π^2*t))=(1/2:ℝ) by field_simp] at c
  rw [show 1/(8*π^2)/(1/(4*π^2))=(1/2:ℝ) by field_simp;norm_num] at m
  constructor
  · apply c.congr'
    filter_upwards [top.eventually_gt_atTop 1] with p h
    change 1<p at h
    have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast h)
    exact div_div_div_cancel_right₀ (mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega) : 0<(p:ℝ))) lp).ne' _ _
  · apply m.congr'
    filter_upwards [top.eventually_gt_atTop 1] with p h
    change 1<p at h
    have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast h)
    exact div_div_div_cancel_right₀ (sq_pos_of_pos lp).ne' _ _

theorem signed_cancellation {t : ℝ} (ht : 0<t) :
    Tendsto (fun p : ℕ => contribution p (t*√(p:ℝ))/((p:ℝ)*(log p)^2)) primes (𝓝 0) := by
  have s := (ThetaHardyAllHeightMass.signed ht false).sub (ThetaHardyAllHeightMass.signed ht true)
  rw [sub_self] at s
  apply s.congr
  intro p
  rw [←sub_div,←signed_parts p (mul_nonneg (show 0≤t by linarith) (sqrt_nonneg _)),div_div]

theorem signed_pareto {s t : ℝ} (hs : 0< s) (ht : 0<t) (neg : Bool) :
    Tendsto (fun p : ℕ => ((aboveSign p (s*√(p:ℝ)) neg).card:ℝ)/(aboveSign p (t*√(p:ℝ)) neg).card)
      primes (𝓝 (t/s)) := by
  have sp : 0< s := by linarith
  have tp : 0<t := by linarith
  have v := (counts hs neg).div (counts ht neg)
    (by positivity : 1/(2*π^2*t)≠0)
  rw [show 1/(2*π^2*s)/(1/(2*π^2*t))=t/s by field_simp] at v
  apply v.congr'
  filter_upwards [top.eventually_gt_atTop 1] with p h
  change 1<p at h
  have lp := log_pos (show (1:ℝ)<p by exact_mod_cast h)
  exact div_div_div_cancel_right₀ (mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega) : 0<(p:ℝ))) lp).ne' _ _

theorem exceptions {t ε : ℝ} (ht : 0<t) (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ X : ℕ,2≤X →
      ((primeSet (unbalanced t ε) X).card:ℝ)≤C*X/(log X)^2 := by
  have each (s : Bool) : ∀ᶠ p in primes,
      |fraction p (t*√(p:ℝ)) s-1/2|<ε ∧ |massFraction p (t*√(p:ℝ)) s-1/2|<ε := by
    obtain ⟨a,b⟩ := limits ht s
    simpa only [Real.dist_eq] using ((Metric.tendsto_nhds.mp a ε he).and (Metric.tendsto_nhds.mp b ε he))
  have all := (univ : Finset Bool).eventually_all.mpr (fun s _ => each s)
  have h : ∀ᶠ p in primes,¬unbalanced t ε p := by
    filter_upwards [all] with p h
    rintro ⟨s,e|e⟩
    · exact (h s (mem_univ s)).1.not_ge e
    · exact (h s (mem_univ s)).2.not_ge e
  change thin (fun p => ¬¬unbalanced t ε p) at h
  exact mono h (fun _ _ a => not_not_intro a)

theorem density_one {t ε : ℝ} (ht : 0<t) (he : 0<ε) :
    Tendsto (fun X : ℕ => ((primeSet (unbalanced t ε) X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) :=
  density (exceptions ht he)

end Arxiv.«2501.03234».ThetaHardyAllHeightBalance
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightBalance.signed_cancellation
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightBalance.signed_pareto
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightBalance.limits
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightBalance.exceptions
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightBalance.density_one

#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightBalance.counts
