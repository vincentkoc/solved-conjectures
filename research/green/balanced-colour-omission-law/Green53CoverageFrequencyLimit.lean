import Green53SampleCoverageMoments
import Green53CoverageVariance

/-! # Mean square convergence from one and two sampled colours -/

open scoped Pointwise

open Finset Filter Real
open scoped Classical Topology
namespace Green51BalancedOmissions

theorem label_fraction_risk {X : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,Nonempty (X n)]
    (L : ℕ → ℕ) (G : ∀ n,X n → Finset (Fin (L n))) (grow : Tendsto L atTop atTop) (a : ℝ)
    (choices : ∀ r,1 ≤ r → r ≤ 2 → ∀ I : ∀ n,Finset (Fin (L n)),(∀ᶠ n in atTop,(I n).card=r) →
      Tendsto (fun n => event_mean (fun x => I n⊆G n x)) atTop (𝓝 (a^r))) :
    Tendsto (fun n => finite_mean (fun x => (((G n x).card:ℝ)/L n-a)^2)) atTop (𝓝 0) := by
  have one : Tendsto (fun n => finite_mean (fun x => ((G n x).card:ℝ))/(L n:ℝ)) atTop (𝓝 a) := by
    simpa using label_factorial_moment L G grow 1 (choices 1 le_rfl (by decide))
  have two := label_factorial_moment L G grow 2 (choices 2 (by decide) le_rfl)
  have z := one.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
  have h := (((two.const_mul 2).add z).sub (one.const_mul (2*a))).add_const (a^2)
  rw [show 2*(a^2/(Nat.factorial 2:ℝ))+0-2*a*a+a^2=0 by norm_num;ring] at h
  apply h.congr
  intro n
  exact (coverage_variance_identity (fun x => (G n x).card) (L n) a).symm

theorem label_fraction_concentration {X : ℕ → Type*} [∀ n,Fintype (X n)] (f : ∀ n,X n → ℝ)
    (a : ℝ) (risk : Tendsto (fun n => finite_mean (fun x => (f n x-a)^2)) atTop (𝓝 0)) {ε : ℝ} (ep : 0 < ε) :
    Tendsto (fun n => event_mean (fun x => ε ≤ |f n x-a|)) atTop (𝓝 0) := by
  have upper := risk.div_const (ε^2)
  rw [zero_div] at upper
  apply squeeze_zero' _ _ upper
  · apply Eventually.of_forall
    intro n
    unfold event_mean finite_mean
    positivity
  · apply Eventually.of_forall
    intro n
    rw [le_div_iff₀ (sq_pos_of_pos ep),mul_comm]
    exact coverage_deviation_bound (f n) a ep

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.label_fraction_risk
#print axioms Green51BalancedOmissions.label_fraction_concentration
