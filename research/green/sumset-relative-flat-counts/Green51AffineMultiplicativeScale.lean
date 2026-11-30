import Green51FlatFamilyConstants
import Green51SurjectiveQuotientDensity
import Green51BinaryAutomorphismOrder
import Green51TransitiveMeanContraction

/-! # The exact multiplicative correction to a single graph chart -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw
open scoped Classical Topology

noncomputable def carrierScale (n r : ℕ) : ℝ := (Fintype.card (Carrier (n+r) r):ℝ)/(2:ℝ)^(r*n)
noncomputable def limitingScale (r : ℕ) : ℝ := (2:ℝ)^(r*(r+1))/(Nat.card (OutputAut r):ℝ)

theorem scale_one_le (n r : ℕ) : 1≤ carrierScale n r := by
  rw [carrierScale,le_div_iff₀ (by positivity),one_mul]
  have inject : Function.Injective (@graphCarrier n r) := fun _ _ h => pulled_injective (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective _ inject
  rw [map_count] at h
  exact_mod_cast h

theorem scaled_mean (n r k : ℕ) : fullMean n r k=carrierScale n r*graphMean n r k := by
  unfold fullMean carrierScale graphMean
  field_simp

theorem finite_scale (n r : ℕ) : carrierScale n r=
    (ontoCount (n+r) r:ℝ)/(2:ℝ)^(r*(n+r))*limitingScale r := by
  have h : (Fintype.card (Carrier (n+r) r):ℝ)*(Nat.card (OutputAut r):ℝ)=(ontoCount (n+r) r:ℝ)*(2:ℝ)^r := by
    have hn := family_identity (n+r) r
    simpa only [Carrier,Fintype.card_coe,ontoCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℝ) hn
  have ap : (0:ℝ)< Nat.card (OutputAut r) := by exact_mod_cast output_card_pos r
  unfold carrierScale limitingScale
  rw [Nat.mul_add,Nat.mul_succ,pow_add,pow_add]
  field_simp [ap.ne']
  exact h

theorem scale_limit {r : ℕ} (hr : 0< r) : Tendsto (fun n => carrierScale n r) atTop (𝓝 (limitingScale r)) := by
  have idx : Tendsto (fun n : ℕ => n+r) atTop atTop := by
    rw [tendsto_atTop]
    intro j
    filter_upwards [eventually_ge_atTop j] with n hn
    omega
  have h := ((onto_fraction_limit hr).comp idx).mul_const (limitingScale r)
  rw [one_mul] at h
  apply h.congr'
  exact Eventually.of_forall fun n => (finite_scale n r).symm

theorem limiting_scale_one : limitingScale 1=4 := by rw [limitingScale,output_card_one];norm_num

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.scale_one_le
#print axioms Green51AffineCountConcentration.scaled_mean
#print axioms Green51AffineCountConcentration.finite_scale
#print axioms Green51AffineCountConcentration.scale_limit
#print axioms Green51AffineCountConcentration.limiting_scale_one
