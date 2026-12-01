import TelgarskyCubicEndpoints

/-! A fixed margin below the quarter threshold controls every intervening slope. -/

set_option pp.fullNames true

open Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

theorem cubic_slope_parameters {A : ℝ} (hA : 0 < A) (hcrit : A < 1 / 4) :
    ∃ t γ : ℝ, 1 < t ∧ 0 < γ ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, t * d < 1 / 2 ∧ ∀ k : ℕ, (k : ℝ) * d ^ 3 = A →
        ∀ y : ℝ, 0 ≤ y → y ≤ t * d →
          8 * (k : ℝ) * y ^ 3 / (1 - 4 * y ^ 2) ^ 2 + γ ≤ 2 / (1 + 2 * y) := by
  have htlim : Tendsto (fun t : ℝ => A * t ^ 3) (𝓝[>] 1) (𝓝 (A * 1 ^ 3)) := by
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hwin := htlim.eventually (gt_mem_nhds (show A * 1 ^ 3 < 1 / 4 by simpa only [one_pow,mul_one] using hcrit))
  have hboth : ∀ᶠ u : ℝ in 𝓝[>] 1, 1 < u ∧ A * u ^ 3 < 1 / 4 :=
    Filter.Eventually.and self_mem_nhdsWithin hwin
  obtain ⟨t,ht,hat⟩ := hboth.exists
  change 1 < t at ht
  change A * t ^ 3 < 1 / 4 at hat
  let B := A * t ^ 3
  let γ := (2 - 8 * B) / 2
  have hγ : 0 < γ := by dsimp [γ,B]; linarith
  refine ⟨t,γ,ht,hγ,?_⟩
  let f := fun d : ℝ => 8 * B / (1 - 4 * (t * d) ^ 2)^2 + γ
  let g := fun d : ℝ => 2 / (1 + 2 * (t * d))
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have hfg : f 0 < g 0 := by dsimp [f,g,γ,B]; norm_num; linarith
  have hnear := hf.eventually_lt hg hfg
  have ht₀ : 0 < t := by linarith
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT (show 0 < 1 / (2 * t) by positivity)] with d hsmall hd
  have hwide := (lt_div_iff₀ (show 0 < 2 * t by positivity)).mp hd.2
  have htd : 0 ≤ t * d := mul_nonneg ht₀.le hd.1.le
  have hh : t * d < 1 / 2 := by linarith
  refine ⟨hh,?_⟩
  intro k hk y hy hy'
  have hpos : 0 < 1 - 4 * (t*d)^2 := by
    nlinarith only [mul_pos (show 0 < 1 / 2 - t*d by linarith) (show 0 < 1 / 2 + t*d by linarith)]
  have hab : 1 - 4 * (t*d)^2 ≤ 1 - 4*y^2 := by
    nlinarith only [pow_le_pow_left₀ hy hy' 2]
  have hn : 8 * (k : ℝ) * y ^ 3 ≤ 8 * B := by
    dsimp [B]
    rw [← hk]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 3) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hr : 8 * (k : ℝ) * y ^ 3 / (1 - 4 * y ^ 2) ^ 2 ≤ 8 * B / (1 - 4 * (t*d) ^ 2) ^ 2 :=
    div_le_div₀ (by dsimp [B]; positivity) hn (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hab _)
  have hs : 8 * (k : ℝ) * y ^ 3 / (1 - 4 * y ^ 2) ^ 2 + γ ≤ f d := by
    dsimp [f]; linarith only [hr]
  apply (hs.trans hsmall.le).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

#print axioms Arxiv.«0911.2077».UpperHalf.cubic_slope_parameters

end Arxiv.«0911.2077».UpperHalf
