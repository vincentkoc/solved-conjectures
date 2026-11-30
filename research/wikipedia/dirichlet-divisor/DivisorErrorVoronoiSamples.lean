import DivisorErrorVoronoiShortAverage
/-! One-sided samples in a short interval, obtained from its signed integral. -/
noncomputable section
open Real Finset MeasureTheory
namespace DirichletDivisorProblem.VoronoiSmoothing

def level (b h : ℝ) := ((1 + log (⌊b⌋₊:ℝ))^2 + 1)/sqrt h

theorem polynomial_integrable {a b : ℝ} (ab : a ≤ b) : IntervalIntegrable polynomial volume a b := by
  have F : IntervalIntegrable (fixed ⌊b⌋₊) volume a b := by
    have eq : fixed ⌊b⌋₊ = ∑ n ∈ Icc 1 ⌊b⌋₊,(fun t : ℝ => coeff n*cutoffMode n t) := by
      funext t
      simp only [fixed,Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum _ (fun n _ => (integrable n a b).const_mul (coeff n))
  apply F.congr
  intro t ht
  rw [Set.uIoc_of_le ab] at ht
  exact fixed_agrees (Nat.floor_mono ht.2)

theorem samples {a b : ℝ} (ab : a < b) :
    (∃ s ∈ Set.Icc a b,polynomial s ≤ level b (b-a)) ∧
    (∃ s ∈ Set.Icc a b,-level b (b-a) ≤ polynomial s) := by
  let h := b-a
  have hp : 0 < h := sub_pos.mpr ab
  have sqr := sqrt_pos.mpr hp
  have strict : sqrt h*(1+log (⌊b⌋₊:ℝ))^2 < h*level b h := by
    unfold level
    rw [←mul_div_assoc,lt_div_iff₀ sqr]
    calc
      _ = (sqrt h)^2*(1+log (⌊b⌋₊:ℝ))^2 := by ring
      _ < _ := by rw [sq_sqrt hp.le];nlinarith only [hp]
  have pick {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
      (bound : (∫ t in a..b, f t) ≤ sqrt h*(1+log (⌊b⌋₊:ℝ))^2) :
      ∃ t ∈ Set.Icc a b, f t ≤ level b h := by
    by_contra! bad
    have H := intervalIntegral.integral_mono_on ab.le (intervalIntegrable_const (c:=level b h)) hf (fun t ht => (bad t ht).le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    exact (not_lt_of_ge (H.trans bound)) strict
  have A := short_average ab.le
  have I := polynomial_integrable ab.le
  refine ⟨pick I (le_abs_self _ |>.trans A),?_⟩
  obtain ⟨s,hs,hl⟩ := pick (f:=fun t => -polynomial t) I.neg (by rw [intervalIntegral.integral_neg];exact (neg_le_abs _).trans A)
  change -polynomial s ≤ level b (b-a) at hl
  exact ⟨s,hs,by linarith⟩

#print axioms DirichletDivisorProblem.VoronoiSmoothing.polynomial_integrable
#print axioms DirichletDivisorProblem.VoronoiSmoothing.samples
end DirichletDivisorProblem.VoronoiSmoothing
