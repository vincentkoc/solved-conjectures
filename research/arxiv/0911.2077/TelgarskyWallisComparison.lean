import TelgarskyEntropyEstimates
import TelgarskyTailDerivatives

/-! Wallis' estimate compares the two slopes on a cube-root interval around one half. -/

open ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

/-- Squared form of the lower Wallis bound. -/
theorem central_wallis (k : ℕ) :
    2 * (4 ^ k : ℝ) ^ 2 ≤ Real.pi * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) ^ 2 := by
  have hw := Real.Wallis.W_le k
  rw [Real.Wallis.W_eq_factorial_ratio] at hw
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at hc
  have hf : ((2 * k).factorial : ℝ) = ((2 * k).choose k : ℝ) * (k.factorial : ℝ) ^ 2 := by
    exact_mod_cast (show (2 * k).factorial = (2 * k).choose k * k.factorial ^ 2 by
      rw [← hc]; ring)
  have hC : 0 < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ 2 * k by omega)
  have hF : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [hf] at hw
  have hw' := (div_le_iff₀ (by positivity)).mp hw
  have htwo : (2 : ℝ) ^ (4 * k) = (4 ^ k : ℝ) ^ 2 := by
    rw [show 4 * k=2 * k * 2 by omega, pow_mul, pow_mul]; norm_num
  rw [htwo] at hw'
  by_contra! hlt
  have := mul_lt_mul_of_pos_right hlt (pow_pos hF 4)
  linarith only [this, hw']

/-- Clear the positive normalizing factors of the two squared slopes. -/
theorem squared_slope_comparison (k : ℕ) (hk : 0 < k) {p v b g E : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hb : 0 ≤ b)
    (hb' : p * b = (k : ℝ) * ((2 * k).choose k : ℝ) * v ^ k)
    (hg : g ^ 2 * (16 * Real.pi * v ^ 3) = (k : ℝ) * E)
    (h : (1 + 1 / (2 * (k : ℝ))) * (2 * p) ^ 2 * E < (4 * v) ^ (2 * k + 3)) : g < b := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := mul_lt_mul_of_pos_left h (show 0 < 2 * (k : ℝ) ^ 2 by positivity)
  have he : (2 * (k : ℝ) ^ 2) * ((1 + 1 / (2 * (k : ℝ))) * (2 * p) ^ 2 * E) =
      (2 * (k : ℝ) + 1) * 4 * p ^ 2 * ((k : ℝ) * E) := by field_simp; ring
  rw [he, ← hg] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (central_wallis k)
    (show 0 ≤ 64 * (k : ℝ) ^ 2 * (v ^ k) ^ 2 * v ^ 3 by positivity)
  have hpowers : (4 * v) ^ (2 * k + 3) = 64 * (4 ^ k : ℝ) ^ 2 * (v ^ k) ^ 2 * v ^ 3 := by
    rw [pow_add, show 2 * k=k * 2 by omega, pow_mul, mul_pow]; ring
  rw [hpowers] at h₁
  have h₄ : (2 * (k : ℝ) + 1) * 4 * p ^ 2 * (g ^ 2 * (16 * Real.pi * v ^ 3)) <
      (2 * (k : ℝ) + 1) * 4 * p ^ 2 * (b ^ 2 * (16 * Real.pi * v ^ 3)) := by
    calc
      _ < _ := h₁
      _ = (2 * (4 ^ k : ℝ) ^ 2) * (64 * (k : ℝ) ^ 2 * (v ^ k) ^ 2 * v ^ 3) := by ring
      _ ≤ _ := h₂
      _ = (2 * (k : ℝ) + 1) * 4 * (p * b) ^ 2 * (16 * Real.pi * v ^ 3) := by rw [hb']; ring
      _ = _ := by ring
  have hf : 0 < (2 * (k : ℝ) + 1) * 4 * p ^ 2 * (16 * Real.pi * v ^ 3) := by positivity
  have hgs : g ^ 2 < b ^ 2 := by
    apply lt_of_mul_lt_mul_left (a := (2 * (k : ℝ) + 1) * 4 * p ^ 2 * (16 * Real.pi * v ^ 3)) _ hf.le
    linarith only [h₄]
  nlinarith [sq_nonneg (b - g)]

noncomputable def tailGap (k : ℕ) (p : ℝ) : ℝ :=
  binomialPrefix (2 * k) k p - cdf (gaussianReal 0 1) (score k p)

private noncomputable def binomialSlope (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) * ((2 * k).choose k : ℝ) * p ^ (k - 1) * (1 - p) ^ k

private theorem gap_derivative (k : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    HasDerivAt (tailGap k) (normalSlope k p - binomialSlope k p) p := by
  have hb := prefix_derivative (2 * k) k (by omega) p
  rw [show 2 * k - k=k by omega] at hb
  have hg := (normal_cdf_derivative (score k p)).comp p (score_derivative k hp hq)
  convert hb.sub hg using 1 <;> try rfl
  unfold normalSlope binomialSlope
  ring

private theorem slope_order (k : ℕ) {p : ℝ} (hp : 1 / 2 < p) (hq : p ≤ 3 / 4)
    (hsize : 4 + 17 * (p - 1 / 2) < 16 * (k : ℝ) * (p - 1 / 2) ^ 3) : normalSlope k p < binomialSlope k p := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : p < 1 := by linarith
  have hk : 0 < k := by
    by_contra! hh
    rw [show k=0 by omega] at hsize
    push_cast at hsize
    linarith
  have hv : 0 < p * (1 - p) := mul_pos hp₀ (sub_pos.mpr hp₁)
  apply squared_slope_comparison k hk hp₀ hv (by unfold binomialSlope; positivity)
    (E := Real.exp (-(score k p) ^ 2))
  · unfold binomialSlope
    have hpow : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [mul_pow, ← hpow]
    ring
  · exact gaussian_slope_squared k hp₀ hp₁
  · have h := slope_exponent k (d := p - 1 / 2) (by linarith) (by linarith) hsize
    rw [score_square k hp₀ hp₁]
    have he : 1 + 2 * (p - 1 / 2)=2 * p := by ring
    have hv' : 1 - 4 * (p - 1 / 2) ^ 2 = 4 * (p * (1 - p)) := by ring
    rw [he, hv'] at h
    rw [hv']; simpa only [neg_mul, neg_div] using h

/-- The tail gap decreases up to a fixed upper bias within the controlled interval. -/
theorem gap_antitone (k : ℕ) {p t A : ℝ} (hp : 1 / 2 < p) (hu : p ≤ t) (ht : t ≤ 3 / 4)
    (hsize : A ≤ (k : ℝ) * (p - 1 / 2) ^ 3) (hcrit : 4 + 17 * (t - 1 / 2) < 16 * A) :
    tailGap k t ≤ tailGap k p := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc p t) := gap_derivative k
    (p := x) (by linarith [hx.1]) (by linarith [hx.2])
  have hm : AntitoneOn (tailGap k) (Set.Icc p t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => normalSlope k x - binomialSlope k x)
      (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      obtain ⟨hl, hr⟩ := interior_subset hx
      apply sub_nonpos.mpr
      apply (slope_order k (lt_of_lt_of_le hp hl) (hr.trans ht) _).le
      have hb := hsize.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith : p - 1 / 2 ≤ x - 1 / 2) 3) (Nat.cast_nonneg k))
      linarith
  exact hm ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu

#print axioms Arxiv.«0911.2077».UpperHalf.central_wallis
#print axioms Arxiv.«0911.2077».UpperHalf.squared_slope_comparison
#print axioms Arxiv.«0911.2077».UpperHalf.gap_antitone

end Arxiv.«0911.2077».UpperHalf
