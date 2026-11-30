import MicroscopicTaylorQuotient
import MicroscopicCramerMoments

/-! A finite criterion and the value of the microscopic weighting for the pinned
similarity matrix. All quantities in the criterion are sums of powers of distances. -/

open Equiv Finset Filter
open scoped Topology

namespace Arxiv.«2607.05349».MomentTest

variable (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X]

noncomputable def detMoment (k : ℕ) : ℝ := ∑ σ : Perm X, sgn σ * (freq σ)^k

noncomputable def colMoment (i : X) (k : ℕ) : ℝ := ∑ σ : Perm X, sgn σ * (freqAt i σ)^k

/-- The denominator's first nonzero signed moment occurs before `(card X)!`. -/
theorem first_moment : ∃ k < (Fintype.card X).factorial,
    (∀ j < k, detMoment X j = 0) ∧ detMoment X k ≠ 0 := by
  classical
  obtain ⟨k, hk, nz⟩ := nonzero_det_jet (X := X)
  rw [det_jet] at nz
  let ex : ∃ i, detMoment X i ≠ 0 := ⟨k, nz⟩
  refine ⟨Nat.find ex, (Nat.find_min' ex nz).trans_lt hk, ?_, Nat.find_spec ex⟩
  intro i hi
  simpa using Nat.find_min ex hi

theorem limit_of_moments {k : ℕ} (hz : ∀ j < k, detMoment X j = 0)
    (hn : detMoment X k ≠ 0) (hc : ∀ i j, j < k → colMoment X i j = 0) :
    Tendsto (weighting X) (𝓝[>] 0) (𝓝 fun i => colMoment X i k / detMoment X k) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp_rw [weighting_ratio]
  simpa only [numerator_jet, det_jet, colMoment, detMoment] using
    quotient_limit (numerator_analytic i) (det_analytic (X := X))
      (fun j hj => (det_jet j).trans (hz j hj)) (fun h => hn ((det_jet (X := X) k).symm.trans h))
      (fun j hj => (numerator_jet i j).trans (hc i j hj))

theorem test_at_first_moment {k : ℕ} (hz : ∀ j < k, detMoment X j = 0)
    (hn : detMoment X k ≠ 0) :
    HasMicroscopicWeighting X ↔ ∀ i j, j < k → colMoment X i j = 0 := by
  constructor
  · rintro ⟨v, hv⟩ i j hj
    have hi := tendsto_pi_nhds.mp hv i
    simp_rw [weighting_ratio] at hi
    exact (numerator_jet i j).symm.trans (quotient_necessity (numerator_analytic i)
      (det_analytic (X := X)) (fun l hl => (det_jet l).trans (hz l hl))
      (fun h => hn ((det_jet (X := X) k).symm.trans h)) hi j hj)
  · exact fun hc => ⟨_, limit_of_moments X hz hn hc⟩

/-- A bounded finite test on the actual distance matrix, including the singular cases. -/
theorem finite_criterion :
    HasMicroscopicWeighting X ↔ ∃ k < (Fintype.card X).factorial,
      (∀ j < k, detMoment X j = 0) ∧ detMoment X k ≠ 0 ∧
        ∀ i j, j < k → colMoment X i j = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, hz, hn⟩ := first_moment X
    exact ⟨k, hk, hz, hn, (test_at_first_moment X hz hn).mp h⟩
  · rintro ⟨k, _, hz, hn, hc⟩
    exact (test_at_first_moment X hz hn).mpr hc

/-- If the microscopic weighting fails to exist, a physical coordinate has a pole.
The indices and its nonzero leading coefficient are determined by finite signed moments. -/
theorem pole_of_no_weighting (bad : ¬ HasMicroscopicWeighting X) :
    ∃ (i : X) (j k : ℕ), j < k ∧ k < (Fintype.card X).factorial ∧
      (colMoment X i j / j.factorial) / (detMoment X k / k.factorial) ≠ 0 ∧
      Tendsto (fun t => t^(k-j) * weighting X t i) (𝓝[>] 0)
        (𝓝 ((colMoment X i j / j.factorial) / (detMoment X k / k.factorial))) := by
  classical
  obtain ⟨k, hk, gz, gn⟩ := first_moment X
  have no := (test_at_first_moment X gz gn).not.mp bad
  push Not at no
  obtain ⟨i, m, hm, nz⟩ := no
  let ex : ∃ j, colMoment X i j ≠ 0 := ⟨m, nz⟩
  let j := Nat.find ex
  have hj : j < k := (Nat.find_min' ex nz).trans_lt hm
  have jn : colMoment X i j ≠ 0 := Nat.find_spec ex
  refine ⟨i, j, k, hj, hk, div_ne_zero (div_ne_zero jn (by positivity))
    (div_ne_zero gn (by positivity)), ?_⟩
  simp_rw [weighting_ratio]
  simpa only [numerator_jet, det_jet, detMoment, colMoment] using
    quotient_pole (numerator_analytic i) (det_analytic (X := X)) hj.le
      (fun l hl => (numerator_jet i l).trans (by simpa [colMoment] using Nat.find_min ex hl))
      (fun l hl => (det_jet l).trans (gz l hl)) (fun h => gn ((det_jet (X := X) k).symm.trans h))

theorem source_statement :
    (type_of% @microscopic_weighting_iff_finite_concentration) =
      (¬ ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] [MetricSpace Y],
        HasMicroscopicWeighting Y ↔ HasFiniteConcentration (distanceMatrix Y)) := rfl

#print axioms Arxiv.«2607.05349».MomentTest.pole_of_no_weighting
#print axioms Arxiv.«2607.05349».MomentTest.first_moment
#print axioms Arxiv.«2607.05349».MomentTest.limit_of_moments
#print axioms Arxiv.«2607.05349».MomentTest.test_at_first_moment
#print axioms Arxiv.«2607.05349».MomentTest.finite_criterion
#print axioms Arxiv.«2607.05349».MomentTest.source_statement

end Arxiv.«2607.05349».MomentTest
