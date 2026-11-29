import Green51CriticalWindow

/-! # A Wallis bound at dimension 2k + 2/3 -/

open Real Filter Green51Hyperplane
open scoped Topology
namespace Green51CircuitBoundary

/-- Wallis product corrected to the fractional dimension 2k + 2/3. -/
noncomputable def correctedWallis (k : ℕ) : ℝ := Wallis.W k * ((2 * (k : ℝ) + 1) / (2 * k + 2 / 3))

theorem corrected_succ (k : ℕ) :
    correctedWallis k ≤ correctedWallis (k + 1) ∧ (0 < k → correctedWallis k < correctedWallis (k + 1)) := by
  have w := Wallis.W_pos k
  unfold correctedWallis
  rw [Wallis.W_succ]
  push_cast
  constructor
  · field_simp
    nlinarith [mul_nonneg w.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · intro hk
    have pos : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
    nlinarith [mul_pos w pos]

theorem corrected_limit : Tendsto correctedWallis atTop (𝓝 (π / 2)) := by
  have den : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 2 / 3) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  have frac : Tendsto (fun k : ℕ => (1 / 3 : ℝ) / (2 * k + 2 / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop den
  have lim := Wallis.tendsto_W_nhds_pi_div_two.mul (tendsto_const_nhds.add frac :
    Tendsto (fun k : ℕ => (1 : ℝ) + 1 / 3 / (2 * k + 2 / 3)) atTop (𝓝 (1 + 0)))
  simp only [add_zero, mul_one] at lim
  apply lim.congr
  intro k
  unfold correctedWallis
  congr 1
  field_simp
  ring

theorem fractional_wallis (k : ℕ) (hk : 0 < k) :
    1 < (2 * π) * (2 * (k : ℝ) + 2 / 3) * (Green51Hyperplane.halfLayer k)^2 := by
  have mono : Monotone correctedWallis := monotone_nat_of_le_succ (fun i => (corrected_succ i).1)
  have bound : correctedWallis (k + 1) ≤ π / 2 := ge_of_tendsto corrected_limit
    ((eventually_ge_atTop (k + 1)).mono (fun _ h => mono h))
  have strict := ((corrected_succ k).2 hk).trans_le bound
  unfold correctedWallis at strict
  have cross : Wallis.W k * (2 * (k : ℝ) + 1) < π / 2 * (2 * k + 2 / 3) := by
    rw [← mul_div_assoc] at strict
    exact (div_lt_iff₀ (by positivity)).mp strict
  have id := wallis_identity k
  have multiplied := mul_lt_mul_of_pos_right cross (sq_pos_of_pos (Green51Hyperplane.halfLayer_pos k))
  nlinarith only [id, multiplied]

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.correctedWallis
#print axioms Green51CircuitBoundary.corrected_succ
#print axioms Green51CircuitBoundary.corrected_limit
#print axioms Green51CircuitBoundary.fractional_wallis
