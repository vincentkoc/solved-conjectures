import Green51ComparablePrimeWeight
import Green51ReciprocalPairDecomposition

/-! # First and second orders for semiprime root spectra under reciprocal sampling -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Filter Real Topology Green51RootSizeSieve Green51PrimeTupleSpectra Green51OrdinaryPrimeSpectra

noncomputable def correction : ℝ := (⨆ X,bulkMass X)-(247/210:ℝ)^2

theorem reciprocal_second_order (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => (mass X)^2*failure 2 X-(247/105)*mass X) atTop (𝓝 correction) := by
  apply ((bulk_limit pnt).sub_const ((247/210:ℝ)^2)).congr'
  filter_upwards [eventually_ge_atTop 7] with X big
  rw [bulk_identity big]
  ring

theorem reciprocal_first_order (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => mass X*failure 2 X) atTop (𝓝 (247/105:ℝ)) := by
  have div := (reciprocal_second_order pnt).div_atTop mass_grows
  have add := div.add_const (247/105:ℝ)
  rw [zero_add] at add
  apply add.congr'
  filter_upwards [eventually_ge_atTop 2] with X two
  have pos := (mass_pos two).ne'
  change ((mass X)^2*failure 2 X-247/105*mass X)/mass X+247/105=_
  field_simp
  <;> ring

theorem two_sampling_laws (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((failed 2 X).card:ℝ)*log X/X) atTop (𝓝 (247/210:ℝ)) ∧
    Tendsto (fun X : ℕ => mass X*failure 2 X) atTop (𝓝 (247/105:ℝ)) :=
  ⟨semiprime_error_limit pnt,reciprocal_first_order pnt⟩

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.correction
#print axioms Green51SemiprimeReadouts.reciprocal_second_order
#print axioms Green51SemiprimeReadouts.reciprocal_first_order
#print axioms Green51SemiprimeReadouts.two_sampling_laws
