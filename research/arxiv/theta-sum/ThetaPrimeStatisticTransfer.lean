import ThetaLiftedPrimeMeasures

/-! Prime statistics with vanishing metric error along the primes have the same empirical limit. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrimeStatisticTransfer
open ThetaLiftedPrimeMeasures ThetaNaturalPrimeMeans ThetaPrimeLaw

theorem mapped {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]
    (f : ℕ → E) {g : E → H} (hg : Measurable g) (X : ℕ) :
    ProbabilityMeasure.map (ThetaLiftedPrimeMeasures.empirical f X) hg.aemeasurable=
      ThetaLiftedPrimeMeasures.empirical (g ∘ f) X := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map g (Measure.map (fun p : Sample X => f p.val) (PMF.uniformOfFintype _).toMeasure)=_
  rw [Measure.map_map hg (measurable_of_countable _)]
  rfl

theorem approximate {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {a b : ℕ → E} {ν : ProbabilityMeasure E}
    (close : ∀ ε : ℝ,0<ε → ∀ᶠ p : ℕ in atTop,p.Prime → dist (a p) (b p)<ε)
    (hb : Tendsto (ThetaLiftedPrimeMeasures.empirical b) atTop (𝓝 ν)) :
    Tendsto (ThetaLiftedPrimeMeasures.empirical a) atTop (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro φ bound lip
  obtain ⟨K,hK⟩ := lip
  have T := tendsto_iff_forall_lipschitz_integral_tendsto.mp hb φ bound ⟨K,hK⟩
  have t : Tendsto (primeMean (fun p => φ (b p))) atTop (𝓝 (∫ x,φ x ∂ν)) :=
    T.congr' ((eventually_ge_atTop 2).mono fun X hx => integral hx b hK.continuous.measurable)
  have z : Tendsto (primeMean (fun p => φ (a p)-φ (b p))) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε he
    have hk : 0<(K:ℝ)+1 := by positivity
    filter_upwards [close (ε/((K:ℝ)+1)) (div_pos he hk)] with p hp prime
    have v := (lt_div_iff₀ hk).mp (hp prime)
    have w := hK.dist_le_mul (a p) (b p)
    rw [Real.dist_eq] at w
    rw [sub_zero]
    nlinarith only [w,v,dist_nonneg (x:=a p) (y:=b p)]
  have H := z.add t
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 2] with X hx
  rw [integral hx a hK.continuous.measurable,← mean_add]
  congr 1
  funext p
  exact sub_add_cancel ..

#print axioms mapped
#print axioms approximate
end Arxiv.«2501.03234».ThetaPrimeStatisticTransfer
