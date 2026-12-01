import TelgarskySingleCrossing
import TelgarskyCentralStrictness

/-! The last admissible nondegenerate bias is attained and attains equality. -/

set_option pp.fullNames true

open ProbabilityTheory Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

/-- The supremum of the nondegenerate upper-half biases satisfying the original central
tail inequality. The set has a greatest element for every positive even sample size. -/
noncomputable def lastBias (k : ℕ) : ℝ := sSup (permissible k)

theorem last_bias_crossing (k : ℕ) (hk : 0 < k) :
    IsGreatest (permissible k) (lastBias k) ∧ tailGap k (lastBias k) = 0 ∧
    (∀ p : ℝ, 1/2 < p → p < lastBias k → tailGap k p < 0) ∧
    (∀ p : ℝ, lastBias k < p → p < 1 → 0 < tailGap k p) := by
  have hv : ∀ᶠ q : ℝ in 𝓝[<] 1, q ∈ Set.Ioo (1/2) 1 ∧ 0 < tailGap k q :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (by norm_num)) (endpoint_failure_each k hk)
  obtain ⟨q,⟨hq,hq'⟩,hpos⟩ := hv.exists
  have hc : ContinuousOn (tailGap k) (Set.Icc (1/2) q) := by
    intro x hx
    exact (continuousAt_gap k (by linarith [hx.1]) (hx.2.trans_lt hq')).continuousWithinAt
  obtain ⟨b,hb,hzero⟩ := intermediate_value_Icc hq.le hc
    (show (0 : ℝ) ∈ Set.Icc (tailGap k (1/2)) (tailGap k q) from ⟨(gap_half_negative k).le,hpos.le⟩)
  have hb₀ : 1/2 < b := lt_of_le_of_ne hb.1 (by
    intro he; rw [← he] at hzero; linarith only [hzero,gap_half_negative k])
  have hb₁ := hb.2.trans_lt hq'
  have hafter {x : ℝ} (hx : b < x) (hx' : x < 1) : 0 < tailGap k x :=
    gap_positive_after k hk hb₀ hx hx' hzero.ge
  have hm : IsGreatest (permissible k) b := by
    constructor
    · exact ⟨⟨hb₀,hb₁⟩,hzero.le⟩
    · intro x hx
      by_contra! hh
      exact (hafter hh hx.1.2).not_ge hx.2
  rw [lastBias,hm.csSup_eq]
  refine ⟨hm,hzero,?_,fun x hx hx' => hafter hx hx'⟩
  intro x hxl hxu
  by_contra! hh
  exact (gap_positive_after k hk hxl hxu hb₁ hh).ne' hzero

/-- Every positive even sample size has exactly one upper-half bias where the inclusive
binomial and uncorrected Gaussian tails are equal, with strict signs on both sides. -/
theorem central_slud_crossover (k : ℕ) (hk : 0 < k) :
    lastBias k ∈ Set.Ioo (1/2 : ℝ) 1 ∧
      ∀ p : unitInterval, 1/2 < (p : ℝ) → (p : ℝ) < 1 →
        let B := (binomial (2*k) p).real (Set.Icc k (2*k))
        let G := 1 - cdf (gaussianReal 0 1) (score k p)
        (G < B ↔ (p : ℝ) < lastBias k) ∧ (G = B ↔ (p : ℝ) = lastBias k) ∧
          (B < G ↔ lastBias k < (p : ℝ)) := by
  obtain ⟨hm,hzero,hlo,hhi⟩ := last_bias_crossing k hk
  refine ⟨hm.1.1,?_⟩
  intro p hp hu
  have hgap : tailGap k p =
      (1 - cdf (gaussianReal 0 1) (score k p)) - (binomial (2*k) p).real (Set.Icc k (2*k)) := by
    rw [tailGap,prefix_eq_missing]; ring
  rcases lt_trichotomy (p : ℝ) (lastBias k) with h|h|h
  · have ht := hlo p hp h
    rw [hgap] at ht
    simp only [h,h.ne,h.not_gt,iff_true,iff_false]
    constructor <;> first | linarith | constructor <;> linarith
  · rw [←h,hgap] at hzero
    simp only [← h,lt_irrefl,iff_false,iff_true]
    constructor <;> first | linarith | constructor <;> linarith
  · have ht := hhi p h hu
    rw [hgap] at ht
    simp only [h,h.ne',h.not_gt,iff_true,iff_false]
    constructor <;> first | linarith | constructor <;> linarith

/-- The scaled cubic location of the greatest permissible bias converges to one quarter. -/
theorem last_bias_limit :
    Tendsto (fun k : ℕ => (k : ℝ) * (lastBias k - 1 / 2)^3) atTop (𝓝 (1 / 4)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlt : max a 0 < 1 / 4 := max_lt ha (by norm_num)
    obtain ⟨A,hA,hcrit⟩ := exists_between hlt
    have hpos := (le_max_right a 0).trans_lt hA
    filter_upwards [eventually_gt_atTop 0,subcritical_level hpos hcrit] with k hk hv
    have hm := (last_bias_crossing k hk).1
    obtain ⟨p,hp,he⟩ := hv
    have hu := hm.2 hp
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp.1.1.le) (sub_le_sub_right hu (1 / 2)) 3
    have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    exact ((le_max_left a 0).trans_lt hA).trans_le (he ▸ hmul)
  · intro b hb
    filter_upwards [eventually_gt_atTop 0,supercritical_exclusion hb] with k hk hu
    exact hu (lastBias k) (last_bias_crossing k hk).1.1

#print axioms Arxiv.«0911.2077».UpperHalf.last_bias_crossing
#print axioms Arxiv.«0911.2077».UpperHalf.central_slud_crossover
#print axioms Arxiv.«0911.2077».UpperHalf.last_bias_limit

end Arxiv.«0911.2077».UpperHalf
