import Green51BinomialLayerLoss
import Green51HammingCenterMass

/-! # The deficit of a Hamming ball with a moving number of middle layers -/

open Finset Filter Real Green53ParityThreshold Green51HammingCapacity
open scoped Classical Pointwise Topology
namespace Green51MiddleMass

noncomputable def loss (m r : ℕ) : ℝ := 1/2 - ((Green50Sharp.ball m r).dens:ℝ)

/-- The normalized Hamming-ball deficit is within a quadratic relative error of
the number of omitted middle layers times half the central mass. -/
theorem loss_bounds {m r d : ℕ} (shape : m = 2 * r + d + 1) :
    (m:ℝ) * d * central m ≤ m * loss m r + 2 * d * (d + 1:ℝ)^2 * central m ∧
    loss m r ≤ d * central m := by
  let S := Ico (r + 1) (m - r)
  have num : S.card = d := by dsimp [S]; rw [Nat.card_Ico]; omega
  have s (i) (hi : i ∈ S) : (m:ℝ) * m.choose (m/2) ≤ m * m.choose i + 2 * (d + 1:ℝ)^2 * m.choose (m/2) := by
    obtain ⟨a, b⟩ := mem_Ico.mp hi
    apply layer_loss shape <;> omega
  have t := sum_le_sum s
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, num, ←mul_sum] at t
  have eq := middle_identity shape
  change 2 * (Green50Sharp.ball m r).card + (∑ i ∈ S, m.choose i) = 2^m at eq
  have real : 2 * ((Green50Sharp.ball m r).card:ℝ) + (∑ i ∈ S, (m.choose i:ℝ)) = 2^m := by exact_mod_cast eq
  refine ⟨?_, ?_⟩
  · unfold central loss
    rw [nnratCast_dens]
    simp only [Green50Downsets.Cube, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
      card_univ, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    nlinarith only [t, congrArg (fun z : ℝ => (m:ℝ) * z) real]
  · have mass := ball_mass_unshifted shape
    unfold loss; linarith only [mass]

theorem central_pos (m : ℕ) : 0 < central m := by
  unfold central
  have yes := Nat.choose_pos (show m/2 ≤ m by omega)
  positivity

theorem central_floor (m : ℕ) : (1/√(2 * π))/√((m:ℝ) + 2) < central m := by
  let k := m/2
  by_cases ev : m%2 = 0
  · have h : m = 2 * k := by dsimp [k]; omega
    have w := Green51CriticalWindow.past_odd_layer k (m + 2) (by omega)
    rw [h, central_even]; simpa [h] using w
  · have h : m = 2 * k + 1 := by dsimp [k]; omega
    have w := Green51CriticalWindow.past_odd_layer (k + 1) (m + 2) (by omega)
    rw [h, central_odd]; simpa [h] using w

/-- Both ambient parities have the same central constant. -/
theorem central_limit :
    Tendsto (fun m : ℕ => √(m:ℝ) * central m) atTop (𝓝 (1/√(2 * π))) := by
  let c : ℝ := 1/√(2 * π)
  have ratio := (continuous_sqrt.tendsto (1:ℝ)).comp (tendsto_natCast_div_add_atTop (2:ℝ))
  have left : Tendsto (fun m : ℕ => (√(m:ℝ)/√((m:ℝ) + 2)) * c) atTop (𝓝 c) := by
    have h := ratio.mul (tendsto_const_nhds (x:=c))
    have e (m : ℕ) : √((m:ℝ)/(m + 2)) = √(m:ℝ)/√(m + 2) := Real.sqrt_div (by positivity) _
    simpa only [Function.comp_def, Real.sqrt_one, one_mul, e] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le left tendsto_const_nhds
  · intro m
    have h := mul_le_mul_of_nonneg_left (central_floor m).le (Real.sqrt_nonneg (m:ℝ))
    calc
      _ = √(m:ℝ) * ((1/√(2 * π))/√((m:ℝ) + 2)) := by dsimp [c]; ring
      _ ≤ _ := h
  · intro m; exact (central_sqrt m).le


theorem relative_bounds {m r d : ℕ} (shape : m = 2 * r + d + 1) (pos : 0 < d) :
    1 - 2 * (d + 1:ℝ)^2/m ≤ loss m r / (d * central m) ∧ loss m r / (d * central m) ≤ 1 := by
  have bounds := loss_bounds shape
  have mc : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have dc : 0 < (d:ℝ) := by exact_mod_cast pos
  have denom := mul_pos dc (central_pos m)
  rw [le_div_iff₀ denom, div_le_iff₀ denom, one_mul]
  refine ⟨?_, bounds.2⟩
  apply (le_of_mul_le_mul_left ?_ mc)
  calc
    (m:ℝ) * ((1 - 2 * (d + 1:ℝ)^2/m) * (d * central m)) =
        m * d * central m - 2 * d * (d + 1:ℝ)^2 * central m := by field_simp
    _ ≤ _ := by linarith only [bounds.1]

/-- The sharp first-order constant also holds when the number of omitted middle layers grows. -/
theorem scaled_loss (m r d : ℕ → ℕ)
    (shape : ∀ᶠ t in atTop, m t = 2 * r t + d t + 1 ∧ 0 < d t)
    (ranks : Tendsto m atTop atTop)
    (thin : Tendsto (fun t => ((d t:ℝ) + 1)^2/(m t:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t => √(m t:ℝ) * loss (m t) (r t)/(d t:ℝ)) atTop (𝓝 (1/√(2 * π))) := by
  have first : Tendsto (fun t => 1 - 2 * (((d t:ℝ) + 1)^2/(m t:ℝ))) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (thin.const_mul 2)
  have ratio : Tendsto (fun t => loss (m t) (r t) / ((d t:ℝ) * central (m t))) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' first tendsto_const_nhds
    · filter_upwards [shape] with t h
      simpa only [mul_div_assoc] using (relative_bounds h.1 h.2).1
    · filter_upwards [shape] with t h using (relative_bounds h.1 h.2).2
  have prod := (central_limit.comp ranks).mul ratio
  apply Tendsto.congr' _ (by simpa only [mul_one] using prod)
  filter_upwards [shape] with t h
  change √(m t:ℝ) * central (m t) * (loss (m t) (r t)/((d t:ℝ) * central (m t))) = _
  have cp := (central_pos (m t)).ne'
  have dp : (d t:ℝ) ≠ 0 := by exact_mod_cast h.2.ne'
  field_simp

end Green51MiddleMass

#print axioms Green51MiddleMass.loss
#print axioms Green51MiddleMass.loss_bounds
#print axioms Green51MiddleMass.central_pos
#print axioms Green51MiddleMass.central_floor
#print axioms Green51MiddleMass.central_limit
#print axioms Green51MiddleMass.relative_bounds
#print axioms Green51MiddleMass.scaled_loss
