import Green43AlgebraicPrimeBands

/-! # Lower logarithmic prime weight between two fixed powers -/

namespace Green43AlgebraicWindowWeight

open Finset Filter Real Green43AlgebraicPrimeBands
open scoped Classical Topology

noncomputable def weight (x y : ℝ) : ℝ := ∑ p ∈ band x y, log p / p

theorem weight_add {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    weight x z = weight x y + weight y z := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have union : band x z = band x y ∪ band y z := by
    ext p
    simp only [mem_union, mem_band hx hy, mem_band hy hz, mem_band hx hz]
    grind
  have dis : Disjoint (band x y) (band y z) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact ((mem_band hy hz).mp hq).2.1.not_ge ((mem_band hx hy).mp hp).2.2
  simp only [weight, union, sum_union dis]

theorem weight_mono {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z) :
    weight x y ≤ weight x z := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨pr,pl,ph⟩ := (mem_band hx hy).mp hp
    exact (mem_band hx (hy.trans hyz)).mpr ⟨pr,pl,ph.trans hyz⟩
  · intro p hp _
    have prime := ((mem_band hx (hy.trans hyz)).mp hp).1
    exact div_nonneg (log_nonneg (by exact_mod_cast prime.one_le)) (by positivity)

theorem geometric_bands : ∀ᶠ x : ℝ in atTop, ∀ j : ℕ,
    j * (log 2 / 4) ≤ weight x (x * 8^j) := by
  obtain ⟨X, all⟩ := eventually_atTop.mp octaves
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro j
  induction j with
  | zero => simp [weight,band]
  | succ j ih =>
    let y := x * 8^j
    have hxy : x ≤ y := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have step := all (8^j*x) (by rw [mul_comm]; exact hx.trans hxy)
    rw [mul_comm (8^j : ℝ) x] at step
    have oct : log 2 / 4 ≤ weight y (8*y) := step
    rw [show x * 8^(j+1) = 8*y by dsimp [y]; ring, weight_add (by linarith) hxy (by linarith : y ≤ 8*y)]
    push_cast
    linarith

theorem power_band {α γ : ℝ} (ha : 0 < α) (hg : α < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * log x ≤ weight (x^α) (x^γ) := by
  let b := (γ-α)/log 8
  have lb : 0 < log (8:ℝ) := log_pos (by norm_num)
  have bp : 0 < b := div_pos (sub_pos.mpr hg) lb
  refine ⟨b * (log 2 / 8), mul_pos bp (div_pos (log_pos (by norm_num)) (by norm_num)), ?_⟩
  have grow := Filter.Tendsto.const_mul_atTop bp Real.tendsto_log_atTop
  filter_upwards [grow.eventually_ge_atTop 2, (tendsto_rpow_atTop ha).eventually geometric_bands,
    eventually_ge_atTop (2:ℝ)] with x hb hst hx
  have xp : 0 < x := by linarith
  let j := ⌊b * log x⌋₊
  have up : (j:ℝ) ≤ b * log x := Nat.floor_le (by linarith)
  have down : b * log x < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have low : b * log x / 2 ≤ (j:ℝ) := by linarith
  have pw : x^α * 8^j ≤ x^γ := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_rpow xp, log_pow, log_rpow xp]
    have h := mul_le_mul_of_nonneg_right up lb.le
    dsimp [b] at h
    field_simp at h
    nlinarith
  have mono := weight_mono (x := x^α) (by positivity) (by positivity) pw
  have bound := (hst j).trans mono
  have s := mul_le_mul_of_nonneg_right low (show 0 ≤ log (2:ℝ)/4 by positivity)
  linarith

end Green43AlgebraicWindowWeight

#print axioms Green43AlgebraicWindowWeight.weight
#print axioms Green43AlgebraicWindowWeight.weight_add
#print axioms Green43AlgebraicWindowWeight.weight_mono
#print axioms Green43AlgebraicWindowWeight.geometric_bands
#print axioms Green43AlgebraicWindowWeight.power_band
