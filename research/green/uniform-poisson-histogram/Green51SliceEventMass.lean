import Green51SliceAtomMeans
import Green51OmissionProcessVariation

/-! # Empirical and Poisson masses of arbitrary finite sets of pair counts -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51PopularLayers
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise

noncomputable def empirical_event {n : ℕ} (A : Finset (Cube n)) (J : Finset ℕ) : ℝ :=
  ((univ.filter fun a : Cube n => (representatives A a).card/2∈J).card:ℝ)/(2:ℝ)^n

theorem mass_on {n : ℕ} (A : Finset (Cube n)) (J : Finset ℕ) :
    ∑ j∈J,empirical_mass A j=empirical_event A J := by
  unfold empirical_mass empirical_event
  rw [←sum_div]
  congr 1
  norm_cast
  unfold atom_count
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : (representatives A a).card/2∈J <;> simp [h]

theorem empirical_cap {n : ℕ} (A : Finset (Cube n)) (J : Finset ℕ) : (∑ j∈J,empirical_mass A j)≤1 := by
  rw [mass_on,empirical_event,div_le_one (by positivity)]
  exact_mod_cast (card_filter_le ..).trans_eq (show (univ : Finset (Cube n)).card=2^n by simp [Cube])

noncomputable def poisson_mass (lam : ℝ) (j : ℕ) : ℝ := lam^j/j.factorial*exp (-lam)

theorem poisson_partial (lam : ℝ) :
    Tendsto (fun k => ∑ j∈range k,poisson_mass lam j) atTop (𝓝 1) := by
  apply (Green51BalancedOmissions.poisson_level_total lam).congr
  intro k;apply sum_congr rfl;intros;unfold poisson_mass;ring

theorem poisson_cap {lam : ℝ} (hl : 0≤lam) (J : Finset ℕ) : (∑ j∈J,poisson_mass lam j)≤1 := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (poisson_partial lam)
  filter_upwards [eventually_gt_atTop (J.sup id)] with k hi
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_range.mpr ((le_sup (f:=id) hj).trans_lt hi)
  · intro j _ _;unfold poisson_mass;positivity

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.empirical_event
#print axioms Green51SlicePoissonHistogram.mass_on
#print axioms Green51SlicePoissonHistogram.empirical_cap
#print axioms Green51SlicePoissonHistogram.poisson_mass
#print axioms Green51SlicePoissonHistogram.poisson_partial
#print axioms Green51SlicePoissonHistogram.poisson_cap
