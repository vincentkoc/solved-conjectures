import Green51IncidenceHistogramTails
import Green51EmpiricalTotalVariation

/-! # From finitely many incidence frequencies to the full multiplicity law -/

open scoped Pointwise

open Finset Real Green51SlicePoissonHistogram
namespace Green51CrossSumProfiles
open scoped Classical
variable {V W : Type*} [DecidableEq V]

theorem frequency_cap (Y : Finset W) (H : W→Finset V) (B : Finset V) (J : Finset ℕ) :
    (∑ j∈J,fraction Y H B j)≤1 := by
  unfold fraction
  rw [←sum_div]
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  rw [one_mul]
  simp_rw [row_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _y∈Y,(1:ℝ) := by
             apply sum_le_sum
             intro y _
             by_cases h : (B∩H y).card∈J <;> simp [h]
       _ = _ := by simp

noncomputable def histogram_distance (Y : Finset W) (H : W→Finset V) (B : Finset V) (lam : ℝ) : ℝ :=
  (∑' j, |fraction Y H B j-poisson_mass lam j|)/2

theorem distance_from_atoms (Y : Finset W) (H : W→Finset V) (B : Finset V) {lam η δ : ℝ}
    (hl : 0≤lam) (pos : 0≤η) (h : ℕ) (mass : 1-δ≤∑ j∈range h,poisson_mass lam j)
    (close : ∀ j∈range h, |fraction Y H B j-poisson_mass lam j|≤η) :
    histogram_distance Y H B lam≤δ+2*h*η := by
  have all (J : Finset ℕ) : |∑ j∈J,(fraction Y H B j-poisson_mass lam j)|≤δ+2*h*η := by
    rw [sum_sub_distrib]
    apply (finite_mass_comparison (fraction Y H B) (poisson_mass lam)
      (fun j => by unfold fraction statistic;positivity) (fun j => by unfold poisson_mass;positivity)
      (frequency_cap Y H B) (poisson_cap hl) (range h) pos close mass J).trans_eq
    simp
  have v := event_norm _ all
  unfold histogram_distance
  linarith

noncomputable def away_from_poisson (E : Finset V) (Y : Finset W) (H : W→Finset V) (b : ℕ) (lam ε : ℝ) :=
  (E.powersetCard b).filter fun B => ε≤histogram_distance Y H B lam

theorem finite_test (E : Finset V) (Y : Finset W) (H : W→Finset V) {a b h : ℕ} {lam ε η δ : ℝ}
    (hl : 0≤lam) (hp : 0<η) (eps : δ+4*h*η<ε)
    (mass : 1-δ≤∑ j∈range h,poisson_mass lam j)
    (approx : ∀ j∈range h, |atom E.card a b j-poisson_mass lam j|≤η) :
    away_from_poisson E Y H b lam ε ⊆ (range h).biUnion (fun j => atom_failures E Y H a b j η) := by
  classical
  intro B bad
  obtain ⟨mem,d⟩ := mem_filter.mp bad
  by_contra missed
  have close (j : ℕ) (hj : j∈range h) : |fraction Y H B j-poisson_mass lam j|≤2*η := by
    have ok : |fraction Y H B j-atom E.card a b j|<η := lt_of_not_ge fun outside =>
      missed (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem,outside⟩⟩)
    linarith only [ok,approx j hj,abs_sub_le (fraction Y H B j) (atom E.card a b j) (poisson_mass lam j)]
  have v := distance_from_atoms Y H B hl (show 0≤2*η by positivity) h mass close
  change ε≤histogram_distance Y H B lam at d
  linarith only [v,d,eps]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.frequency_cap
#print axioms Green51CrossSumProfiles.histogram_distance
#print axioms Green51CrossSumProfiles.distance_from_atoms
#print axioms Green51CrossSumProfiles.away_from_poisson
#print axioms Green51CrossSumProfiles.finite_test
