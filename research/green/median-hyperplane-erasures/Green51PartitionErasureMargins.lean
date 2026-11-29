import Green51DeletionWitnessLowerBound

/-! # Transferring representation estimates to deletion-resistant targets -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity Green51DeletionPolicy
open Green51SparseReliability
open scoped Classical Pointwise
namespace Green51PartitionConcentration

theorem target_survival_iff {n : ℕ} (A D : Finset (Cube n)) (t : ℕ)
    (nonzero : ∃ z∈D,z≠0) :
    survives A D t ↔ ∀ z∈D,z≠0 → 2*t < (representatives A z).card := by
  constructor
  · intro ok z hz nz
    exact (survive_nonzero A z nz t).mp (fun B sub er => ok B sub er hz)
  · intro rich B sub er z hz
    by_cases nz : z=0
    · subst z
      obtain ⟨u,hu,nu⟩ := nonzero
      have upper := (rich u hu nu).trans_le (card_filter_le ..)
      have ha : 2*t < (representatives A 0).card := by simpa [representatives] using upper
      have loss := deletion_loss A B 0
      exact (one_pair B 0).mp (by omega)
    · exact (survive_nonzero A z nz t).mpr (rich z hz nz) B sub er

theorem sufficient_target_margin {n L t : ℕ} (A D : Finset (Cube n)) (C : Fin L → Finset (Cube n))
    (lp : 0 < L) (nonzero : ∃ z∈D,z≠0) {err : ℝ}
    (close : ∀ i z,z≠0 → |(L:ℝ)^2*((representatives (C i) z).card:ℝ)-(representatives A z).card| ≤ err)
    (margin : ∀ z∈D,z≠0 → (2*(t:ℝ))*(L:ℝ)^2+err < (representatives A z).card) :
    ∀ i,survives (C i) D t := by
  intro i
  apply (target_survival_iff _ _ _ nonzero).mpr
  intro z hz nz
  have lr : 0 < (L:ℝ) := by exact_mod_cast lp
  have bound := (abs_le.mp (close i z nz)).1
  have cap := margin z hz nz
  have strict : 2*(t:ℝ)*(L:ℝ)^2 < ((representatives (C i) z).card:ℝ)*(L:ℝ)^2 := by
    linarith
  exact_mod_cast (lt_of_mul_lt_mul_right strict (by positivity))

theorem necessary_target_margin {n L t : ℕ} (A D : Finset (Cube n)) (C : Fin L → Finset (Cube n))
    (i : Fin L) {err : ℝ}
    (close : ∀ z,z≠0 → |(L:ℝ)^2*((representatives (C i) z).card:ℝ)-(representatives A z).card| ≤ err)
    (safe : survives (C i) D t) :
    ∀ z∈D,z≠0 → (2*(t:ℝ)+1)*(L:ℝ)^2-err ≤ (representatives A z).card := by
  intro z hz nz
  have k := (survive_nonzero (C i) z nz t).mp (fun B sub er => safe B sub er hz)
  have lower : 2*(t:ℝ)+1 ≤ (representatives (C i) z).card := by
    exact_mod_cast (show 2*t+1≤(representatives (C i) z).card by omega)
  have cap := (abs_le.mp (close z nz)).2
  linarith only [mul_le_mul_of_nonneg_right lower (sq_nonneg (L:ℝ)),cap]

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.target_survival_iff
#print axioms Green51PartitionConcentration.sufficient_target_margin
#print axioms Green51PartitionConcentration.necessary_target_margin
