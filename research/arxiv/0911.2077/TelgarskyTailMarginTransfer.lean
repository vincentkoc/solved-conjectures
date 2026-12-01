import TelgarskyUpperSlopeWindow

/-! Use a uniform slope deficit to compare the actual inclusive binomial and Gaussian tails. -/

set_option pp.fullNames true

open ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

/-- The binomial prefix minus the scaled Gaussian CDF increases across the controlled interval. -/
theorem scaled_gap_order (k : ℕ) (hk : 0 < k) (p t : unitInterval)
    (hp : 1 / 2 < (p : ℝ)) (hpt : (p : ℝ) ≤ t) (ht : (t : ℝ) < 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hm : ∀ x ∈ Set.Icc (p : ℝ) (t : ℝ),
      8 * (k : ℝ) * (x - 1 / 2) ^ 3 / (1 - 4 * (x - 1 / 2) ^ 2) ^ 2 + γ ≤
        2 / (1 + 2 * (x - 1 / 2)))
    : let L := Real.exp (-γ * ((p : ℝ) - 1 / 2))
      binomialPrefix (2 * k) k p - L * cdf (gaussianReal 0 1) (score k p) ≤
      binomialPrefix (2 * k) k t - L * cdf (gaussianReal 0 1) (score k t) := by
  let L := Real.exp (-γ * ((p : ℝ) - 1 / 2))
  let G := fun x => cdf (gaussianReal 0 1) (score k x)
  let F := binomialPrefix (2 * k) k
  let f := fun x => F x - L * G x
  have hd {x : ℝ} (hx : x ∈ Set.Icc (p : ℝ) (t : ℝ)) :
      HasDerivAt f (L * normalSlope k x -
        (k : ℝ) * ((2 * k).choose k : ℝ) * x ^ (k - 1) * (1 - x) ^ k) x := by
    have hx₀ : 0 < x := by linarith [hx.1]
    have hx₁ : x < 1 := hx.2.trans_lt ht
    have hb := prefix_derivative (2 * k) k (by omega) x
    rw [show 2 * k - k = k by omega] at hb
    have hg := (normal_cdf_derivative (score k x)).comp x (score_derivative k hx₀ hx₁)
    convert hb.sub (hg.const_mul L) using 1 <;> try rfl
    unfold normalSlope
    ring
  have hf : MonotoneOn f (Set.Icc (p : ℝ) (t : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
      L * normalSlope k x - (k : ℝ) * ((2 * k).choose k : ℝ) * x ^ (k - 1) * (1 - x) ^ k)
      (convex_Icc _ _)
    · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      obtain ⟨hl,hr⟩ := interior_subset hx
      have hs := upper_slope_window k hk (d := x - 1 / 2) (γ := γ) (by linarith)
        (by linarith) (hm x ⟨hl,hr⟩)
      dsimp only at hs
      rw [show (1 / 2 : ℝ) + (x - 1 / 2) = x by ring] at hs
      have hw : Real.exp (-γ * (x - 1 / 2)) ≤ L := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hγ (sub_nonneg.mpr hl)]
      have hn : 0 ≤ normalSlope k x := by
        unfold normalSlope
        positivity [gaussianPDFReal_nonneg 0 1 (score k x)]
      exact sub_nonneg.mpr (hs.le.trans (mul_le_mul_of_nonneg_right hw hn))
  exact hf (Set.left_mem_Icc.mpr hpt) (Set.right_mem_Icc.mpr hpt) hpt

/-- A bound at the right endpoint and a slope margin transfer validity to the original
inclusive binomial tail at a smaller upper-half bias. -/
theorem upper_tail_from_margin (k : ℕ) (hk : 0 < k) (p t : unitInterval)
    (hp : 1 / 2 < (p : ℝ)) (hpt : (p : ℝ) ≤ t) (ht : (t : ℝ) < 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hm : ∀ x ∈ Set.Icc (p : ℝ) (t : ℝ),
      8 * (k : ℝ) * (x - 1 / 2) ^ 3 / (1 - 4 * (x - 1 / 2) ^ 2) ^ 2 + γ ≤
        2 / (1 + 2 * (x - 1 / 2)))
    (he : binomialPrefix (2 * k) k t <
      (1 - Real.exp (-γ * ((p : ℝ) - 1 / 2))) * cdf (gaussianReal 0 1) (score k p)) :
    1 - cdf (gaussianReal 0 1) (score k p) < (binomial (2 * k) p).real (Set.Icc k (2 * k)) := by
  let L := Real.exp (-γ * ((p : ℝ) - 1 / 2))
  let G := fun x => cdf (gaussianReal 0 1) (score k x)
  let F := binomialPrefix (2 * k) k
  have hstep := scaled_gap_order k hk p t hp hpt ht hγ hm
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hg := mul_nonneg hL (cdf_nonneg (gaussianReal 0 1) (score k t))
  change F p - L * G p ≤ F t - L * G t at hstep
  change F t < (1 - L) * G p at he
  change 0 ≤ L * G t at hg
  have hb : F p < G p := by linarith only [hstep,he,hg]
  change binomialPrefix (2 * k) k p < cdf (gaussianReal 0 1) (score k p) at hb
  rw [prefix_eq_missing] at hb
  linarith

#print axioms Arxiv.«0911.2077».UpperHalf.upper_tail_from_margin

end Arxiv.«0911.2077».UpperHalf
