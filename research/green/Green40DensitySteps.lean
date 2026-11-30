import Green40OptimalRedundancy

/-! # One-coordinate changes of optimal covering density -/

open Filter Topology Green40 Green40OptimalRedundancy Green40BallVolumeGrowth
open scoped ENNReal

namespace Green40DensitySteps

noncomputable def gain (r N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((vol r (N+1):ℝ)/vol r N)

theorem gain_limit (r : ℕ) : Tendsto (gain r) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => ENNReal.ofReal ((vol r (n+1):ℝ)/vol r n)) atTop (𝓝 1)
  simpa only [ENNReal.ofReal_one,Function.comp_def] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (relative_volume r))

private lemma real_density (r N : ℕ) :
    minDensity N r=ENNReal.ofReal ((vol r N : ℝ)/2^capacity r N) := by
  rw [density_at_capacity,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

/-- Gaining a redundancy unit costs a factor of two in density, apart from
the relative increase of the ball volume. -/
theorem step {r N k : ℕ} (h : capacity r N+k≤capacity r (N+1)) :
    (2:ℝ≥0∞)^k*minDensity (N+1) r ≤ gain r N*minDensity N r := by
  have v : (0:ℝ)<vol r N := by exact_mod_cast vol_pos r N
  have small : (2:ℝ)^k*((vol r (N+1):ℝ)/2^(capacity r (N+1))) ≤
      ((vol r (N+1):ℝ)/vol r N)*((vol r N:ℝ)/2^(capacity r N)) := by
    rw [div_mul_div_comm]
    have cancel : ((vol r (N+1):ℝ)*vol r N)/(vol r N*2^(capacity r N)) =
        (vol r (N+1):ℝ)/2^(capacity r N) := by field_simp
    rw [cancel,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
    have bound := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
    rw [pow_add] at bound
    nlinarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (vol r (N+1)) : (0:ℝ)≤_)]
  rw [real_density,real_density,gain,←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal small

theorem step_le (r N : ℕ) : minDensity (N+1) r ≤ gain r N*minDensity N r := by
  simpa using step (k:=0) (r:=r) (N:=N) (by simpa using capacity_mono r (Nat.le_succ N))

theorem jump_le {r N : ℕ} (h : capacity r N<capacity r (N+1)) :
    2*minDensity (N+1) r ≤ gain r N*minDensity N r := by
  simpa using step (k:=1) h

theorem jumps {r : ℕ} (hr : 0<r) : ∀ B, ∃ n≥B, capacity r n<capacity r (n+1) := by
  intro B
  by_contra! h
  have eq (k : ℕ) : capacity r (B+k)=capacity r B := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (le_antisymm (h _ (Nat.le_add_right B k)) (capacity_mono r (Nat.le_succ _))).trans ih
  obtain ⟨n,hn⟩ := tendsto_atTop_atTop.mp (capacity_unbounded hr) (capacity r B+1)
  have c := hn (B+n) (by omega)
  rw [eq] at c
  omega

#print axioms gain_limit
#print axioms step_le
#print axioms jump_le
#print axioms jumps
end Green40DensitySteps
