import ArtinFixedTruncationLimit
import ArtinConstantProductLimit

/-! The full primitive-root mean converges to Artin's constant at fourth-root distribution level. -/

set_option pp.fullNames true

open Finset Filter Real
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

theorem mean_limit_of_level (lev : Level) :
    Tendsto (fun X : ℕ => totalMean X/X.primeCounting) atTop (𝓝 ArtinConstant) := by
  have pi := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have di := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have step : 0 < ε/7 := by positivity
  have Kgood := (Metric.tendsto_nhds.mp finite_product_limit (ε/7) step).and
    ((tendsto_const_nhds.div_atTop (g:=fun K : ℕ => (K:ℝ))
      (a:=(2:ℝ)) tendsto_natCast_atTop_atTop).eventually_lt_const step)
  obtain ⟨K,hK,Kg⟩ := ((eventually_ge_atTop 1).and Kgood).exists
  have pp := pi.eventually (eventually_gt_atTop 0)
  have dd := cutoff_tendsto.eventually (eventually_ge_atTop 1)
  have kc : Tendsto (fun X : ℕ => (K:ℝ)/X.primeCounting) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pi
  have dc : Tendsto (fun X : ℕ => (4:ℝ)/cutoff X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop di
  have close := Metric.tendsto_nhds.mp (fixed_truncation lev K) (ε/7) step
  filter_upwards [pp,dd,kc.eventually_lt_const step,dc.eventually_lt_const step,
    (show Tendsto _ _ _ from lev).eventually_lt_const step,close] with X pos hd hkc hdc he hx
  change 0 < (X.primeCounting:ℝ) at pos
  have e := total_error (X:=X) hK hd (cutoff_fourth _)
  have non := div_nonneg e.1 pos.le
  have err := div_le_div_of_nonneg_right e.2 pos.le
  rw [sub_div] at non err
  rw [add_div,add_div,mul_div_cancel_left₀ _ pos.ne'] at err
  simp only [Real.dist_eq,abs_lt] at hx ⊢
  have near := Kg.1
  rw [Real.dist_eq,abs_lt] at near
  have ks := Kg.2
  constructor <;> linarith only [non,err,hkc,hdc,he,hx.1,hx.2,near.1,near.2,ks]

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.mean_limit_of_level

end ArtinPrimitiveRootsConjecture.TranslatedVariance
