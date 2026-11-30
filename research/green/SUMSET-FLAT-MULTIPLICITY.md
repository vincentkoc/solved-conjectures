# How many affine flats survive in a random binary sumset?

Form \(A\) by taking each point of \(\mathbb F_2^d\) independently with probability \(p_d\). For a fixed \(r\ge1\), let \(Z_r\) count the distinct affine codimension-\(r\) flats contained in \(A+A\). Each flat counts once regardless of its quotient-map presentations. Write \(K\) for the number of missing nonzero directions and \(\lambda_d=(2^d-1)(1-p_d^2)^{2^{d-1}}\) for its mean. Define
\[
a_r=-\log(1-2^{-r}),\qquad c_r=r\log(2)/a_r .
\]

If \((\lambda_d-c_r d)/\sqrt{c_r d}\to x\), then for every \(y>0\),
\[
\Pr\!\left(\log(1+Z_r)>y\sqrt{c_r d}\right)\longrightarrow
\Phi(-x-y/a_r).
\]
All real offsets \(x\) can be realized by choosing the sampling probabilities. The limiting random variable is \(a_r\max(0,-x-G)\), for a standard normal \(G\). At the midpoint, conditional on the sumset containing a flat of this codimension, the limit is \(a_r|G|\). [Original sumset law](sumset-flat-multiplicity/Green51FlatMultiplicityLaw.lean) · [Conditional probability](sumset-flat-multiplicity/Green51ConditionalMultiplicityLaw.lean) · [Flat carriers](sumset-flat-multiplicity/Green51DistinctQuotientFlats.lean)

The finite approximation uses the **observed** omission count. Put \(S(k)=2^{r(d-r)}(1-2^{-r})^k\). For \(k\) independent uniform draws in the cube, let \(Z\) count all affine codimension-\(r\) flats disjoint from their support. The probability that \(\log(1+Z)\) differs from \(\max(0,\log S(k))\) by at least \(t\ge\log 2\) is bounded by
\[
2^{1+r(r+1)}e^{-t}+4r\,2^{r^2}e^{-t/r}.
\]
The first moment counts all distinct affine carriers. For the lower tail, a graph of a linear map in a fixed splitting gives a distinct flat, and the second-moment estimate for those graphs bounds the probability that fewer than half their expected number survive. [First moment](sumset-flat-multiplicity/Green51FlatAvoidanceCounts.lean) · [Graph lower tail](sumset-flat-multiplicity/Green51GraphSubfamilyCounts.lean) · [Finite count inequality](sumset-flat-multiplicity/Green51IidCountError.lean)

Conditioning Bernoulli marks on their cardinality gives a uniform subset of the punctured cube. Repeated draws and zero cost at most \(k^2/2^d\) in event probability. The comparison allows the event itself to depend on \(k\). Applying it to the labelled omissions of the sampled root gives a tight additive error in \(\log(1+Z_r)-\max(0,\log S(K))\) whenever \(1\le\lambda_d\le C d^j\) eventually for fixed \(C,j\). This event comparison transfers the probability law without requiring a moment estimate for the potentially exponential count in the original sumset. [Cardinality-dependent comparison](sumset-flat-multiplicity/Green51CardinalMarkedMixtures.lean) · [Finite physical error](sumset-flat-multiplicity/Green51SumsetMultiplicityBound.lean) · [Polynomial means](sumset-flat-multiplicity/Green51PolynomialMultiplicityErrors.lean)

Bishnoi, D’haeseleer, Gijswijt and Potukuchi study affine blocking by random points. Kim, Lund, Pham and Yoo study incidence thresholds as field size grows. The preceding Green 51 notebook gives the occurrence threshold at fixed codimension in the binary self-sumset. Here the multiplicity fluctuates on the exponential of the standard-deviation scale. The underlying extremal Green 51 question remains open. [Blocking sets, minimal codes and trifferent codes](https://doi.org/10.1112/jlms.12938) · [Threshold functions for incidence properties](https://arxiv.org/abs/2203.12801) · [Occurrence theorem](FIXED-CODIMENSION-FLATS.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Enumeration in dimensions two through four counted 338 distinct carriers across six dimension-codimension pairs. It checked 197,136 root/codimension comparisons, 36 exact ordered first moments, 144 logarithmic tail bounds and 136 punctured-slice comparisons.

Independent qualification checked 418 notebook source hashes and 421 kernel objects. There were 396 prior dependency-closed receipts and 25 fresh checks, including both pinned host modules and the literal comparison. The 22 new modules matched independently compiled objects byte for byte. All 56 new declarations and 1411 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" namespace Green51FlatMultiplicityLaw
open Filter Real Green51GrowingOmissionLaw Green51FixedCodimensionFlats Green51GaussianPlaneWindow
open scoped Topology

private noncomputable def unitProb (x : ℝ) : Set.Icc (0:ℝ) 1 :=
  if h : x∈Set.Icc (0:ℝ) 1 then ⟨x,h⟩ else ⟨0,by constructor <;> norm_num⟩

theorem original {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {x : ℝ} (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    {y : ℝ} (yp : 0< y) : Tendsto (fun n => tail n r (p n) (y*sqrt (flatTarget r n))) atTop
      (𝓝 (normalCDF (-y/gain r-x))) := by
  have eq := valid.mono fun n h => show (unitProb (p n):ℝ)=p n by simp [unitProb,h]
  have lim := scaled_tail hr (fun n => unitProb (p n)) yp (center.congr' (eq.mono fun n h => by simp only [h]))
  exact lim.congr' (eq.mono fun n h => by simp only [h])

theorem conditional {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 0))
    {y : ℝ} (yp : 0< y) : Tendsto (fun n => conditionalTail n r (p n) (y*sqrt (flatTarget r n))) atTop
      (𝓝 (2*normalCDF (-y/gain r))) := by
  have eq := valid.mono fun n h => show (unitProb (p n):ℝ)=p n by simp [unitProb,h]
  have lim := conditional_midpoint hr (fun n => unitProb (p n)) yp (center.congr' (eq.mono fun n h => by simp only [h]))
  exact lim.congr' (eq.mono fun n h => by simp only [h])

theorem calibrated {r : ℕ} (hr : 0< r) (x : ℝ) : ∃ p : ℕ → ℝ,
    (∀ n,p n∈Set.Icc (0:ℝ) 1) ∧ (∀ᶠ n : ℕ in atTop,hole_mean n (p n)=flatTarget r n+x*sqrt (flatTarget r n)) ∧
    ∀ y : ℝ,0< y → Tendsto (fun n => tail n r (p n) (y*sqrt (flatTarget r n))) atTop
      (𝓝 (normalCDF (-y/gain r-x))) := by
  obtain ⟨p,hit⟩ := schedule_exists hr x
  refine ⟨fun n => p n,fun n => (p n).2,hit,fun y yp => scaled_tail hr p yp ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hit] with n h
  simp [h,(sqrt_pos.mpr (target_pos hr n)).ne']

end Green51FlatMultiplicityLaw
~~~
