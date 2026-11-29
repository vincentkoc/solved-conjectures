import Green51SharpProductFailure
import Green51PrimeHarmonicScale

/-! # Sharp exceptional fraction at fixed numbers of distinct prime factors -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51RootSizeSieve Green51PrimeTupleSpectra
open scoped Classical Topology BigOperators

theorem sharp_log_log (pnt : PrimeCountLaw) (j : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      c ≤ log (log X)*missing_fraction (j+2) X ∧ log (log X)*missing_fraction (j+2) X ≤ C := by
  obtain ⟨a,b,ap,bp,cmp⟩ := log_log_comparison
  obtain ⟨u,v,up,vp,rate⟩ := sharp_failure pnt j
  refine ⟨u/b,v/a,div_pos up bp,div_pos vp ap,?_⟩
  filter_upwards [cmp,rate] with X h s
  have nn : 0 ≤ missing_fraction (j+2) X := by unfold missing_fraction; positivity
  constructor
  · rw [div_le_iff₀ bp]
    calc
      u ≤ mass X * missing_fraction (j+2) X := s.1
      _ ≤ _ := (mul_le_mul_of_nonneg_right h.2 nn).trans_eq (by ring)
  · rw [le_div_iff₀ ap]
    calc
      _ = (a*log (log X))*missing_fraction (j+2) X := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h.1 nn).trans s.2

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.sharp_log_log
