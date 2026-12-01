import TelgarskySharpValidity

/-! Valid nondegenerate upper-half biases on the original inclusive binomial tail. -/

set_option pp.fullNames true

open NNReal ProbabilityTheory Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

/-- The real biases above one half for which the uncorrected central Slud inequality holds. -/
def permissible (k : ℕ) : Set ℝ :=
  {p | p ∈ Set.Ioo (1 / 2) 1 ∧ tailGap k p ≤ 0}

theorem permissible_iff (k : ℕ) (p : unitInterval) (hp : 1 / 2 < (p : ℝ)) (hu : (p : ℝ) < 1) :
    (p : ℝ) ∈ permissible k ↔
    1 - cdf (gaussianReal 0 1) (score k p) ≤ (binomial (2*k) p).real (Set.Icc k (2*k)) := by
  simp only [permissible,Set.mem_ofPred_eq,Set.mem_Ioo,hp,hu,and_self,true_and,tailGap,prefix_eq_missing]
  constructor <;> intro h <;> linarith

theorem subcritical_level {A : ℝ} (hA : 0 < A) (hu : A < 1 / 4) :
    ∀ᶠ k : ℕ in atTop, ∃ p ∈ permissible k, (k : ℝ) * (p - 1 / 2)^3 = A := by
  filter_upwards [cube_root_validity hu, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (8*A)] with k hv hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  let d := (A / (k : ℝ)) ^ (3 : ℝ)⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos hA hk₀) _
  have hc : d ^ 3 = A / (k : ℝ) := Real.rpow_inv_natCast_pow (div_nonneg hA.le hk₀.le) (by decide : 3 ≠ 0)
  have he : (k : ℝ) * d ^ 3 = A := by rw [hc]; field_simp
  have hs : d < 1 / 2 := by
    by_contra! h
    have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h 3
    nlinarith only [mul_le_mul_of_nonneg_left hb hk₀.le,he,hk]
  let q : unitInterval := ⟨1 / 2 + d,by constructor <;> linarith⟩
  have hq : 1 / 2 < (q : ℝ) := by change 1 / 2 < 1 / 2 + d; linarith
  have hr : (q : ℝ) < 1 := by change 1 / 2 + d < 1; linarith
  have hval : (k : ℝ) * ((q : ℝ) - 1 / 2)^3 = A := by
    change (k : ℝ) * (1 / 2 + d - 1 / 2)^3 = A
    simpa only [add_sub_cancel_left] using he
  exact ⟨q,(permissible_iff k q hq hr).mpr (hv q hq hval.le).le,hval⟩

theorem supercritical_exclusion {B : ℝ} (hB : 1 / 4 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ p ∈ permissible k, (k : ℝ) * (p - 1 / 2)^3 < B := by
  filter_upwards [cube_root_failure hB] with k h p hp
  have hl := hp.1.1
  have hu := hp.1.2
  let q : unitInterval := ⟨p,⟨by linarith,hu.le⟩⟩
  have hv := (permissible_iff k q hl hu).mp hp
  by_contra! hlarge
  have hf := h q hl hu hlarge
  have hs : (NNReal.sqrt (2*k : ℝ≥0) : ℝ) = Real.sqrt (2 * (k : ℝ)) := by simp
  rw [hs] at hf
  exact (not_lt_of_ge hv) hf

theorem continuousAt_gap (k : ℕ) {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    ContinuousAt (tailGap k) p := by
  exact (prefix_derivative (2*k) k (by omega) p).continuousAt.sub
    ((normal_cdf_derivative (score k p)).continuousAt.comp (score_derivative k hp hu).continuousAt)

#print axioms Arxiv.«0911.2077».UpperHalf.permissible_iff
#print axioms Arxiv.«0911.2077».UpperHalf.subcritical_level
#print axioms Arxiv.«0911.2077».UpperHalf.supercritical_exclusion

end Arxiv.«0911.2077».UpperHalf
