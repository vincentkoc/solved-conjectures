import Green51SlicePoissonHistogram
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Total variation of the complete empirical law of pair counts -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

theorem event_norm {I : Type*} (w : I→ℝ) {δ : ℝ}
    (bound : ∀ J : Finset I, |∑ j∈J,w j|≤δ) : (∑' j,|w j|)≤2*δ := by
  classical
  apply Real.tsum_le_of_sum_le (fun j => abs_nonneg _)
  intro S
  let P := S.filter fun j => 0≤w j
  let M := S.filter fun j => ¬0≤w j
  have eq : ∑ j∈S,|w j|=(∑ j∈P,w j)-(∑ j∈M,w j) := by
    rw [←sum_filter_add_sum_filter_not S (fun j => 0≤w j) (fun j => |w j|)]
    change (∑ j∈P,|w j|)+(∑ j∈M,|w j|)=_
    rw [sum_congr rfl (fun j hj => abs_of_nonneg (mem_filter.mp hj).2),
      sum_congr rfl (fun j hj => abs_of_neg (lt_of_not_ge (mem_filter.mp hj).2)),sum_neg_distrib]
    ring
  rw [eq]
  linarith only [(abs_le.mp (bound P)).2,(abs_le.mp (bound M)).1]

noncomputable def total_variation {n : ℕ} (A : Finset (Cube n)) (lam : ℝ) : ℝ :=
  (∑' j,|empirical_mass A j-poisson_mass lam j|)/2

noncomputable def variation_failures (n s : ℕ) (lam ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ε≤total_variation A lam

theorem variation_subset (n s : ℕ) {lam ε : ℝ} (ep : 0<ε) :
    variation_failures n s lam ε⊆atypical n s lam (ε/2) := by
  classical
  intro A hA
  obtain ⟨mem,bad⟩ := mem_filter.mp hA
  by_contra good
  have all (J : Finset ℕ) : |∑ j∈J,(empirical_mass A j-poisson_mass lam j)|≤ε/2 := by
    rw [sum_sub_distrib,mass_on]
    exact (lt_of_not_ge (fun h => good (mem_filter.mpr ⟨mem,J,h⟩))).le
  have sum := event_norm _ all
  unfold total_variation at bad
  linarith

theorem variation_rate (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k in atTop,
      ((variation_failures (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
      C*exp (-c*((2:ℝ)^(d k)/(s k:ℝ))) := by
  obtain ⟨c,C,cp,CP,event⟩ := exponential_rate d s gd gs room hl mass (ε:=ε/2) (by positivity)
  refine ⟨c,C,cp,CP,?_⟩
  filter_upwards [event] with k h
  exact (div_le_div_of_nonneg_right (show ((variation_failures (d k) (s k) lam ε).card:ℝ)≤
    (atypical (d k) (s k) lam (ε/2)).card by exact_mod_cast card_le_card (variation_subset _ _ ep))
    (by positivity)).trans h

theorem variation_limit (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((variation_failures (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (original d s gd gs room hl mass (ε:=ε/2) (by positivity))
  · exact Eventually.of_forall fun k => by positivity
  exact Eventually.of_forall fun k => div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (variation_subset _ _ ep)) (by positivity)

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.event_norm
#print axioms Green51SlicePoissonHistogram.total_variation
#print axioms Green51SlicePoissonHistogram.variation_failures
#print axioms Green51SlicePoissonHistogram.variation_subset
#print axioms Green51SlicePoissonHistogram.variation_rate
#print axioms Green51SlicePoissonHistogram.variation_limit
