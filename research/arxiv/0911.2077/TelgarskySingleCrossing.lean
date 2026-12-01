import TelgarskyLogSlopeRatio
import TelgarskyFixedSampleEndpoint

/-! Once the Gaussian-minus-binomial slope is nonpositive it stays strictly negative.
The sign of the original tail gap can therefore switch only once. -/

set_option pp.fullNames true

open Filter Topology Set ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

theorem gap_slope_after (k : ℕ) (hk : 0 < k) {p q : ℝ} (hp : 1/2 < p) (hpq : p < q) (hq : q < 1)
    (h : normalSlope k p ≤ prefixSlope k p) : normalSlope k q < prefixSlope k q := by
  have hid {x : ℝ} (hx : 1/2 < x) (hy : x < 1) :
      2*Real.log (prefixSlope k x / normalSlope k x) =
      Real.log (slopeNorm k) + 2*slopeShape k (x-1/2) := by
    have he := slope_log_identity k hk (d := x-1/2) (by linarith) (by linarith)
    simpa only [add_sub_cancel] using he
  have hN : 0 < slopeNorm k := by
    have hC : 0 < ((2*k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ 2*k by omega)
    unfold slopeNorm
    positivity
  have hN1 : slopeNorm k < 1 := by
    unfold slopeNorm
    apply (div_lt_iff₀ (by positivity)).mpr
    simpa using central_wallis_strict_upper k
  have hneg := Real.log_neg hN hN1
  have hGp := (positive_slopes k hk (by linarith : 0 < p) (hpq.trans hq)).2
  have hGq := (positive_slopes k hk (by linarith : 0 < q) hq).2
  have hlog := Real.log_nonneg ((one_le_div hGp).mpr h)
  have h1 := hid hp (hpq.trans hq)
  have h2 := hid (hp.trans hpq) hq
  have hx : 0 < slopeShape k (p-1/2) := by linarith
  have hy := shape_above_after k (sub_pos.mpr hp) (sub_lt_sub_right hpq (1/2))
    (show q-1/2 < 1/2 by linarith) hx
  have hqlog : 0 < Real.log (prefixSlope k q / normalSlope k q) := by linarith
  have hpos := (positive_slopes k hk (by linarith : 0 < q) hq).1
  exact (one_lt_div hGq).mp ((Real.log_pos_iff (div_pos hpos hGq).le).mp hqlog)

theorem gap_secant (k : ℕ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ c ∈ Ioo p q, normalSlope k c - prefixSlope k c = (tailGap k q - tailGap k p)/(q-p) := by
  have hd {x : ℝ} (hx : x ∈ Icc p q) : HasDerivAt (tailGap k) (normalSlope k x - prefixSlope k x) x := by
    have hb := prefix_derivative (2*k) k (by omega) x
    rw [show 2*k-k=k by omega] at hb
    have hg := (normal_cdf_derivative (score k x)).comp x (score_derivative k (hp.trans_le hx.1) (hx.2.trans_lt hq))
    convert hb.sub hg using 1 <;> try rfl
    unfold normalSlope prefixSlope
    ring
  exact exists_hasDerivAt_eq_slope _ _ hpq (fun x hx => (hd hx).continuousAt.continuousWithinAt)
    (fun x hx => hd ⟨hx.1.le,hx.2.le⟩)

theorem gap_positive_after (k : ℕ) (hk : 0 < k) {p q : ℝ} (hp : 1/2 < p)
    (hpq : p < q) (hq : q < 1) (h : 0 ≤ tailGap k p) : 0 < tailGap k q := by
  by_contra! hbad
  obtain ⟨c,hc,hs⟩ := gap_secant k (by linarith : 0 < p) hpq hq
  have hdiff : normalSlope k c ≤ prefixSlope k c := by
    have h' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbad.trans h)) (sub_nonneg.mpr hpq.le)
    linarith
  have he : ∀ᶠ z : ℝ in 𝓝[<] 1, z ∈ Ioo q 1 ∧ 0 < tailGap k z :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hq) (endpoint_failure_each k hk)
  obtain ⟨z,⟨hz,hz'⟩,hpos⟩ := he.exists
  obtain ⟨u,hu,hs'⟩ := gap_secant k (by linarith : 0 < q) hz hz'
  have hdec := gap_slope_after k hk (hp.trans hc.1) (hc.2.trans hu.1) (hu.2.trans hz') hdiff
  have hstrict := div_pos (sub_pos.mpr (hbad.trans_lt hpos)) (sub_pos.mpr hz)
  linarith

#print axioms Arxiv.«0911.2077».UpperHalf.gap_slope_after
#print axioms Arxiv.«0911.2077».UpperHalf.gap_positive_after

end Arxiv.«0911.2077».UpperHalf
