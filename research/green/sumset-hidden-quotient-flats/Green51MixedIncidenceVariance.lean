import Green51MixedGraphMoments
import Green51TransitiveMeanContraction

/-! # Relative graph variance after reserving one coordinate per query -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Module Green53BasisHoles Green51FixedCodimensionFlats Green51AffineCountConcentration
open scoped Classical

theorem mixed_graph_variance (b k h : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean b r k) :
    (∑ a : Chart (b+h) r k h,(((yes graph a).card:ℝ)/graphMean b r k-1)^2)≤
    population (b+h) r k h*excess b r k := by
  let n := b+h
  let v := fun a : Chart n r k h => ((yes graph a).card:ℝ)
  have first : (∑ a,v a)=(Fintype.card (Chart n r k h):ℝ)*graphMean b r k := by
    rw [chart_population,←reduced_mean b r k h]
    exact chart_first n r k h
  have second : (∑ a,(v a)^2)≤(Fintype.card (Chart n r k h):ℝ)*(graphMean b r k)^2*(1+excess b r k) := by
    rw [chart_population,show (∑ a,(v a)^2)=_ from chart_second n k h hr]
    have coeff : 0≤ population n r k h*(weight r k h)^2*family n r := by unfold population pop family;positivity
    have p := mul_le_mul_of_nonneg_left (weighted_excess b r k h large) coeff
    apply p.trans_eq
    change population n r k h*(weight r k h)^2*family n r*(family n r*(1+excess b r k))=_
    calc
      _ = population n r k h*(family n r*weight r k h)^2*(1+excess b r k) := by ring
      _ = _ := by rw [show family n r*weight r k h=graphMean b r k from reduced_mean b r k h]
  have result := relative_variance v (expected_pos b k hr) first second
  rw [chart_population] at result
  exact result

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.mixed_graph_variance
