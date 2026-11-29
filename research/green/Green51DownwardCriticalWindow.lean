import Green51HammingDeficit
import Green51DownwardDoubleCapacity

/-! # Moving density thresholds for downward closed doubles -/

open Finset Filter Real Green53ParityThreshold Green51HammingCapacity Green51DownwardDiameter
open scoped Classical Pointwise Topology
namespace Green51MiddleMass

noncomputable def deficit (n d : ℕ) : ℝ := 1/2 - (capacity n (n - d - 1):ℝ)/2^n

theorem deficit_model {n m r d : ℕ} (shape : m = 2 * r + d + 1) (lo : m ≤ n) (hi : n ≤ m + 1) :
    deficit n d = loss m r := by
  have card : ((Green50Sharp.ball m r).dens:ℝ) = ((∑ i ∈ range (r + 1), m.choose i : ℕ):ℝ)/2^m := by
    rw [nnratCast_dens, Green50HammingDensity.ball_count]
    simp [Green50Downsets.Cube, Fintype.card_pi]
  unfold deficit loss
  rw [card]
  congr 1
  rcases (show n = m ∨ n = m + 1 by omega) with same|same <;> subst n
  · rw [capacity, if_neg (by omega), if_pos (by omega), show (m - d - 1)/2 = r by omega]
  · rw [capacity, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
      show (m + 1 - d - 1)/2 = r by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- At growing codimensions below the square-root scale, both parities have the same
first-order optimal density deficit. -/
theorem scaled_capacity (n d : ℕ → ℕ) (ranks : Tendsto n atTop atTop)
    (fits : ∀ᶠ t in atTop, 0 < d t ∧ d t < n t)
    (thin : Tendsto (fun t => ((d t:ℝ) + 1)^2/(n t:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t => √(n t:ℝ) * deficit (n t) (d t)/(d t:ℝ)) atTop (𝓝 (1/√(2 * π))) := by
  let r t := (n t - d t - 1)/2
  let m t := 2 * r t + d t + 1
  have near : ∀ᶠ t in atTop, 0 < m t ∧ m t ≤ n t ∧ n t ≤ m t + 1 := by
    filter_upwards [fits] with t ht
    dsimp [m, r]; omega
  have mr : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [near, tendsto_atTop.mp ranks (k + 1)] with t ht big
    omega
  have ratios : Tendsto (fun t => (n t:ℝ)/(m t:ℝ)) atTop (𝓝 1) := by
    have upper := (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat.comp mr)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using upper)
    · filter_upwards [near] with t ht
      apply (le_div_iff₀ (by exact_mod_cast ht.1 : 0 < (m t:ℝ))).mpr
      simpa using (show (m t:ℝ) ≤ n t by exact_mod_cast ht.2.1)
    · filter_upwards [near] with t ht
      have positive : 0 < (m t:ℝ) := by exact_mod_cast ht.1
      have h : (n t:ℝ) ≤ m t + 1 := by exact_mod_cast ht.2.2
      field_simp
      linarith only [h]
  have thin' : Tendsto (fun t => ((d t:ℝ) + 1)^2/(m t:ℝ)) atTop (𝓝 0) := by
    apply Tendsto.congr' _ (by simpa using thin.mul ratios)
    filter_upwards [near] with t ht
    have nz : (n t:ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le ht.1 ht.2.1).ne'
    field_simp
  have shape := fits.mono (fun t h => (show m t = 2 * r t + d t + 1 ∧ 0 < d t from ⟨rfl, h.1⟩))
  have limit := scaled_loss m r d shape mr thin'
  have sr := (continuous_sqrt.tendsto (1:ℝ)).comp ratios
  apply Tendsto.congr' _ (by simpa only [Real.sqrt_one, one_mul] using sr.mul limit)
  filter_upwards [near] with t h
  have val := deficit_model (n:=n t) (m:=m t) (r:=r t) (d:=d t) rfl h.2.1 h.2.2
  have nz : √(m t:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast h.1)).ne'
  dsimp [Function.comp_def]
  rw [Real.sqrt_div (by positivity), val]
  field_simp



theorem fixed_capacity_limit (d : ℕ) (pos : 0 < d) :
    Tendsto (fun n : ℕ => √(n:ℝ) * deficit n d) atTop (𝓝 ((d:ℝ)/√(2 * π))) := by
  have scaled := scaled_capacity id (fun _ => d) tendsto_id
    ((eventually_gt_atTop d).mono fun _ h => ⟨pos, h⟩)
    (tendsto_const_div_atTop_nhds_zero_nat (((d:ℝ) + 1)^2))
  have h := scaled.mul (tendsto_const_nhds (x:=(d:ℝ)))
  have nz : (d:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have value : (1/√(2 * π)) * (d:ℝ) = (d:ℝ)/√(2 * π) := by ring
  simpa only [id_eq, div_mul_cancel₀ _ nz, value] using h

end Green51MiddleMass

#print axioms Green51MiddleMass.deficit
#print axioms Green51MiddleMass.deficit_model
#print axioms Green51MiddleMass.scaled_capacity
#print axioms Green51MiddleMass.fixed_capacity_limit
