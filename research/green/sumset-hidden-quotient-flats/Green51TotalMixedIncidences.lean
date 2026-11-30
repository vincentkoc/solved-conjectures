import Green51MovingMixedCarriers
import Green51MixedIncidenceVariance

/-! # Relative variance of all affine carriers selected by both tuples -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51AffineCountConcentration
open scoped Classical

noncomputable def complete {d : ℕ} (r : ℕ) {k h : ℕ} (a : Sample (Cube d) k h) : ℝ :=
  ∑ s : Carrier d r,incidence a s
noncomputable def completeMean (d r k h : ℕ) : ℝ := (Fintype.card (Carrier d r):ℝ)*weight r k h

theorem weight_positive {r : ℕ} (hr : 0< r) (k h : ℕ) : 0< weight r k h :=
  mul_pos (pow_pos (clear_pos hr) _) (pow_pos (by unfold inside;positivity) _)

theorem average_normalized {b r k h : ℕ} (hr : 0< r) (a : Sample (Cube (b+h+r)) k h) :
    (∑ g : Motion (b+h+r),chartCount ((motionSample (b+h+r) k h g).symm a)/graphMean b r k)=
    (Fintype.card (Motion (b+h+r)):ℝ)*(complete r a/completeMean (b+h+r) r k h) := by
  letI : Nonempty (Carrier (b+h+r) r) := ⟨graphCarrier (0:Hom (b+h) r)⟩
  have sz : (0:ℝ)< Fintype.card (Carrier (b+h+r) r) := by exact_mod_cast Fintype.card_pos (α:=Carrier (b+h+r) r)
  rw [←sum_div,chart_average,←reduced_mean b r k h,map_count]
  unfold complete completeMean family
  push_cast
  field_simp [sz.ne',(weight_positive hr k h).ne']
  <;>ring

theorem total_mixed_variance (b k h : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean b r k) :
    (∑ a : Sample (Cube (b+h+r)) k h,(complete r a/completeMean (b+h+r) r k h-1)^2)≤
      population (b+h) r k h*excess b r k := by
  let d := b+h+r
  have chart : (∑ a : Sample (Cube d) k h,(chartCount a/graphMean b r k-1)^2)≤ population (b+h) r k h*excess b r k := by
    have e := (splitSample (b+h) r k h).sum_comp (fun a => (((yes graph a).card:ℝ)/graphMean b r k-1)^2)
    exact e.le.trans (mixed_graph_variance b k h hr large)
  apply centered_contraction (G:=Motion d) (fun a => complete r a/completeMean d r k h)
    (fun g a => chartCount ((motionSample d k h g).symm a)/graphMean b r k) 1 _ (average_normalized hr)
  intro g
  exact ((motionSample d k h g).symm.sum_comp (fun a => (chartCount a/graphMean b r k-1)^2)).le.trans chart

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.weight_positive
#print axioms Green51HiddenQuotientExperiments.average_normalized
#print axioms Green51HiddenQuotientExperiments.total_mixed_variance
