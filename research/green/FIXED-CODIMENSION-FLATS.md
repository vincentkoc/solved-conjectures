# Largest flats in Bernoulli binary sumsets

Choose each point of \(\mathbb F_2^d\) independently with probability \(p_d\), forming \(A\). Let \(M_d\) be the largest affine dimension in \(A+A\), using the definition from Green 51. The mean number of missing nonzero directions is \(\lambda_d=(2^d-1)(1-p_d^2)^{2^{d-1}}\). For each fixed integer \(r\ge1\), put
\[
c_r=\frac{r\log 2}{-\log(1-2^{-r})}.
\]
If \((\lambda_d-c_r d)/\sqrt{c_r d}\to x\), then \(\Pr(M_d\ge d-r)\to\Phi(-x)\), where \(\Phi\) is the standard normal distribution function. Every real \(x\) occurs. If the standardized mean tends to minus or plus infinity, the probability tends to one or zero, respectively. [Gaussian law and calibration](fixed-codimension-flats/Green51CalibratedFlatReadout.lean) · [Outer limits](fixed-codimension-flats/Green51FixedCodimensionFlats.lean)

The \(c_r\) increase strictly. If \(\lambda_d/d\to a\) with \(c_r<a<c_{r+1}\), then \(M_d=d-r-1\) with probability tending to one. For example, \(c_1=1\) and \(c_2=2\log 2/\log(4/3)\approx4.81884\), so at \(\lambda_d/d\to2\) the largest dimension is \(d-2\). In the critical window at any \(r\ge2\), dimensions \(d-r\) and \(d-r-1\) have limiting probabilities \(\Phi(-x)\) and \(1-\Phi(-x)\). [Dimension probabilities](fixed-codimension-flats/Green51FixedCodimensionFlats.lean)

For \(k\) independent uniform points of \(\mathbb F_2^d\) with \(d=n+r\), consider linear graphs from \(\mathbb F_2^n\) to \(\mathbb F_2^r\). The expected number disjoint from the points is \(S=2^{rn}(1-2^{-r})^k\). The probability that some affine codimension-\(r\) flat misses the points is at most \(2^{r(r+1)}S\). For \(S\ge1\) the probability that every flat meets the points is at most \(r2^{r^2}S^{-1/r}\). The lower estimate counts surviving linear graphs. The joint avoidance probability of two graphs depends on the rank of their difference. Summing over ranks and interpolating their normalized overlaps bounds the second moment. [Graph intersections](fixed-codimension-flats/Green51BinaryGraphAvoidance.lean) · [Rank sum](fixed-codimension-flats/Green51RankLayerWeights.lean) · [Finite window](fixed-codimension-flats/Green51IidFlatWindow.lean)

Conditioning independent marks on their number gives a uniform subset of the nonzero directions. Replacing \(k\) ordered draws by that subset costs at most \(k^2/2^d\) in event probability. Averaging the error and applying the labelled omission law transfers the count window to the actual sumset. The two cutoffs a fixed number of points either side of \(c_r(d-r)\) have the same binomial Gaussian limit. The finite bounds above make both remaining errors arbitrarily small as that number grows. [Ordered-sample comparison](fixed-codimension-flats/Green51OrderedMarkMixtures.lean) · [Finite sumset comparison](fixed-codimension-flats/Green51PhysicalFlatCountWindow.lean) · [Vacancy approximation](GROWING-OMISSION-LAW.md)

Bishnoi, D’haeseleer, Gijswijt and Potukuchi give the affine blocking-set first moment for uniformly sampled points. The earlier quotient-threshold notebook treats missing fibres for independent binary bases and Hamming deletions. Kumar, Li, Mosheiff and Shavit give threshold bounds in code dimension for local properties of random linear codes. Kim, Lund, Pham and Yoo give a blocking threshold for fixed flat dimension over growing finite fields in Theorem 1.8. Here the probability samples the root \(A\) and measures the largest affine dimension in its self-sumset. Green 51's extremal question remains open. [Blocking sets, minimal codes and trifferent codes](https://doi.org/10.1112/jlms.12938) · [Quotient threshold](MEDIAN-QUOTIENT-THRESHOLD.md) · [Random linear code thresholds](https://arxiv.org/abs/2611.07661) · [Threshold functions for incidence properties](https://arxiv.org/abs/2203.12801) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Direct enumeration checked 8,612 ordered graph pairs, 24 exact second moments and 240 finite overlap bounds. The larger-rank dimension criterion matched all 131,328 comparisons across the 65,792 binary root subsets in dimensions three and four. Ninety numerical calibrations tested six codimensions through dimension 256.


Independent qualification checked 401 notebook source hashes and 404 kernel objects. There were 356 prior dependency-closed receipts and 48 fresh checks, including both pinned host modules and the literal comparison. The 35 new modules matched independently compiled objects byte for byte. All 96 new declarations and 1368 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" namespace Green51FixedCodimensionFlats
open Filter Real Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology

theorem outside {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) :
    let f := fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)
    (Tendsto f atTop atBot → Tendsto (fun n => readout n r (p n)) atTop (𝓝 1)) ∧
    (Tendsto f atTop atTop → Tendsto (fun n => readout n r (p n)) atTop (𝓝 0)) :=
  outside_reference hr p valid (Green51FixedCodimensionFlats.calibrated hr)

theorem jump_limit {r : ℕ} {p : ℕ → ℝ} {a b : ℝ}
    (high : Tendsto (fun n => readout n (r+1) (p n)) atTop (𝓝 a))
    (low : Tendsto (fun n => readout n r (p n)) atTop (𝓝 b)) :
    Tendsto (fun n => exactDimension n (r+1) (p n)) atTop (𝓝 (a-b)) := by
  apply (high.sub low).congr'
  filter_upwards [eventually_ge_atTop r] with n h
  exact (dimension_jump n r (p n) (by omega)).symm

theorem between {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {a : ℝ} (l : slope r< a) (u : a< slope (r+1))
    (rate : Tendsto (fun n => hole_mean n (p n)/dimension n) atTop (𝓝 a)) :
    Tendsto (fun n => exactDimension n (r+1) (p n)) atTop (𝓝 1) := by
  have R := Nat.succ_pos r
  have high := (outside R p valid).1 ((standardized_direction R rate).1 u)
  have low := (outside hr p valid).2 ((standardized_direction hr rate).2 l)
  simpa only [sub_zero] using jump_limit high low

theorem critical_dimensions {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {x : ℝ} (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget (r+1) n)/sqrt (flatTarget (r+1) n)) atTop (𝓝 x)) :
    Tendsto (fun n => exactDimension n (r+1) (p n)) atTop (𝓝 (normalCDF (-x))) ∧
    Tendsto (fun n => exactDimension n (r+2) (p n)) atTop (𝓝 (1-normalCDF (-x))) := by
  have R := Nat.succ_pos r
  have rate := critical_ratio R center
  have low := (outside hr p valid).2 ((standardized_direction hr rate).2 (slope_lt_succ hr))
  have mid := Green51FixedCodimensionFlats.original R p valid center
  have next := (outside (Nat.succ_pos (r+1)) p valid).1 ((standardized_direction (Nat.succ_pos (r+1)) rate).1 (slope_lt_succ R))
  exact ⟨by simpa only [sub_zero] using jump_limit mid low,jump_limit next mid⟩

theorem twice_dimension (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (rate : Tendsto (fun n => hole_mean n (p n)/dimension n) atTop (𝓝 2)) :
    Tendsto (fun n => exactDimension n 2 (p n)) atTop (𝓝 1) := by
  apply between (r:=1) (by decide) p valid (a:=2) _ _ rate
  · rw [slope_one];norm_num
  · change 2< slope 2
    rw [rank_two_slope]
    apply (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))).mpr
    linarith [Real.strictMonoOn_log (by norm_num : (0:ℝ)<4/3) (by norm_num : (0:ℝ)<2) (by norm_num : (4/3:ℝ)<2)]

end Green51FixedCodimensionFlats
~~~
