import Erdos66SubintervalCancellation

/-! Necessary unsmoothed counting and Fourier estimates for an arbitrary
witness to the pinned ordered logarithmic representation law. -/

open Filter Finset Real AdditiveCombinatorics Erdos66AbelSquareIdentity
  Erdos66HardCutoffProfile Erdos66UniformDiscLaw
open scoped Topology

namespace Erdos66RepresentationWitness

theorem positive {A : Set ℕ} {c : ℝ} (nz : c ≠ 0)
    (law : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (𝓝 c)) : 0 < c := by
  apply lt_of_le_of_ne _ nz.symm
  apply ge_of_tendsto law
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact div_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hn))

theorem counting_law {A : Set ℕ} {c : ℝ} (nz : c ≠ 0)
    (law : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (count A N : ℝ) / sqrt ((N:ℝ)*log N)) atTop (𝓝 (2*sqrt (c/π))) := by
  simpa only [scale, Erdos66PolynomialSpectralTests.factor, abs_of_pos (positive nz law)] using
    counting law

theorem interval_law {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (𝓝 c))
    {w : ℕ → ℂ} (unit : ∀ N, ‖w N‖ = 1)
    (far : Tendsto (fun N : ℕ => (N:ℝ) * ‖1-w N‖) atTop atTop)
    {a b : ℕ → ℕ} (ab : ∀ N, a N ≤ b N) (bn : ∀ N, b N ≤ N) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc (a N) (b N), term A (w N) n) /
      (sqrt ((N:ℝ)*log N) : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨B, est⟩ := Erdos66SubintervalCancellation.intervals law (half_pos ep)
  filter_upwards [eventually_ge_atTop B, far.eventually_ge_atTop (B:ℝ),
    eventually_ge_atTop (2:ℕ)] with N nB sep np
  have sp : 0 < sqrt ((N:ℝ)*log N) := sqrt_pos.mpr (mul_pos
    (by exact_mod_cast (by omega : 0 < N)) (log_pos (by exact_mod_cast (by omega : 1 < N))))
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos sp, div_lt_iff₀ sp]
  exact (est N nB (w N) (unit N) sep (a N) (b N) (ab N) (bn N)).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self ep) sp)

end Erdos66RepresentationWitness
