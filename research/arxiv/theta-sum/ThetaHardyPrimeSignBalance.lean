import ThetaHardyPrimeBalancedCounts
import ThetaHardyPrimeBalancedMass
import ThetaHardyBoundarySignCounts

/-! Both the number and mass of large signed canonical rows split equally for density-one primes. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeSignBalance
open ThetaHardyPrimeExceptionFilter ThetaHardySignedTailMass ThetaHardyLargeRowMass ThetaHardyBoundarySignCounts
open ThetaHardySignedTailCounts ThetaHardyThresholdSandwich ThetaPrimeDensity

def massFraction (p : ℕ) (y : ℝ) (neg : Bool) := part p y neg/subtotal p y

theorem limits {t : ℝ} (ht : 4<t) (neg : Bool) :
    Tendsto (fun p : ℕ => fraction p (t*√(p:ℝ)) neg) primes (𝓝 (1/2)) ∧
    Tendsto (fun p : ℕ => massFraction p (t*√(p:ℝ)) neg) primes (𝓝 (1/2)) := by
  have z : (1:ℝ)/(π^2*t)≠0 := by
    have : 0<t := by linarith
    positivity
  have c := (ThetaHardyPrimeBalancedCounts.original ht neg).div (ThetaHardySquareRootTails.original odd top ht) z
  have m := (ThetaHardyPrimeBalancedMass.original ht neg).div (ThetaHardySquareRootMass.original odd top ht)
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

/-- The signed contribution of the selected original rows. -/
def contribution (p : ℕ) (y : ℝ) := ∑ h∈above p y,(S' h p:ℝ)

lemma signed_parts (p : ℕ) {y : ℝ} (hy : 0≤y) :
    contribution p y/p=part p y false-part p y true := by
  unfold contribution part above aboveSign
  rw [sum_div,sum_filter,sum_filter,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  simp only [ThetaHardyQuarterLabels.signValue,Bool.false_eq_true,if_false,if_true,one_mul,
    neg_one_mul,magnitude,lt_abs]
  by_cases pos : y<(S' h p:ℝ)
  · have n : ¬y< -(S' h p:ℝ) := by linarith
    simp [pos,n,abs_of_nonneg (by linarith : 0≤(S' h p:ℝ))]
  · by_cases neg : y< -(S' h p:ℝ)
    · simp [pos,neg,abs_of_nonpos (by linarith : (S' h p:ℝ)≤0),neg_div]
    · simp [pos,neg]

theorem signed_cancellation {t : ℝ} (ht : 4<t) :
    Tendsto (fun p : ℕ => contribution p (t*√(p:ℝ))/((p:ℝ)*(log p)^2)) primes (𝓝 0) := by
  have s := (ThetaHardyPrimeBalancedMass.original ht false).sub (ThetaHardyPrimeBalancedMass.original ht true)
  rw [sub_self] at s
  apply s.congr
  intro p
  rw [←sub_div,←signed_parts p (mul_nonneg (show 0≤t by linarith) (sqrt_nonneg _)),div_div]

theorem signed_pareto {s t : ℝ} (hs : 4< s) (ht : 4<t) (neg : Bool) :
    Tendsto (fun p : ℕ => ((aboveSign p (s*√(p:ℝ)) neg).card:ℝ)/(aboveSign p (t*√(p:ℝ)) neg).card)
      primes (𝓝 (t/s)) := by
  have sp : 0< s := by linarith
  have tp : 0<t := by linarith
  have v := (ThetaHardyPrimeBalancedCounts.original hs neg).div (ThetaHardyPrimeBalancedCounts.original ht neg)
    (by positivity : 1/(2*π^2*t)≠0)
  rw [show 1/(2*π^2*s)/(1/(2*π^2*t))=t/s by field_simp] at v
  apply v.congr'
  filter_upwards [top.eventually_gt_atTop 1] with p h
  change 1<p at h
  have lp := log_pos (show (1:ℝ)<p by exact_mod_cast h)
  exact div_div_div_cancel_right₀ (mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega) : 0<(p:ℝ))) lp).ne' _ _

def unbalanced (t ε : ℝ) (p : ℕ) : Prop := ∃ neg : Bool,
  ε≤|fraction p (t*√(p:ℝ)) neg-1/2| ∨ ε≤|massFraction p (t*√(p:ℝ)) neg-1/2|

theorem exceptions {t ε : ℝ} (ht : 4<t) (he : 0<ε) :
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

theorem density_one {t ε : ℝ} (ht : 4<t) (he : 0<ε) :
    Tendsto (fun X : ℕ => ((primeSet (unbalanced t ε) X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) :=
  density (exceptions ht he)

end Arxiv.«2501.03234».ThetaHardyPrimeSignBalance
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeSignBalance.signed_cancellation
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeSignBalance.signed_pareto
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeSignBalance.limits
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeSignBalance.exceptions
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeSignBalance.density_one
