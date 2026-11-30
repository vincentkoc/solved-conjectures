# How often an optimal linear covering code meets a density threshold

Fix a positive integer radius \(R\). Let \(D(n)\) be the minimum covering density among binary linear codes of length \(n\) and covering radius at most \(R\). For a real threshold \(x\), count the lengths \(n<N\) with \(D(n)\le x\). Dividing this count by \(N\) gives the following classification, including equality at the endpoints. [Pinned definition of the optimum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/40.lean) · [Ordinary frequency theorem](Green40ThresholdFrequencyEndpoints.lean)

| Threshold | Ordinary limiting frequency |
|---|---|
| \(x\le\liminf_n D(n)\) | \(0\) |
| \(\liminf_n D(n)<x<\limsup_n D(n)\) | The limit does not exist. |
| \(\limsup_n D(n)\le x\) | \(1\) |

Weighting each positive length by \(1/n\) gives a limit at **every** threshold. For \(x>0\),
\[
 \lim_{N\to\infty}\frac1{\log N}\sum_{\substack{1\le n<N\\D(n)\le x}}\frac1n
 =\frac1{R\log2}\sum_{j=0}^{R-1}\max\{0,\min\{\log2,\log(x/C_j)\}\}.
\]
Here \(C_j\) is the limiting optimal density at the shortest lengths for redundancies in class \(j\bmod R\). The limit is zero for \(x\le0\). The formula is an equally weighted mixture of the log-uniform distributions on \([C_j,2C_j]\). In particular, the logarithmic frequency of \(a<D(n)\le b\) is at most \(\log(b/a)/\log2\) for \(0<a\le b\). Radius one attains the bound throughout \(1\le a\le b\le2\). For example, at radius one the lengths with \(D(n)\le\sqrt2\) have logarithmic frequency \(1/2\) and no ordinary density. [Harmonic limit](Green40HarmonicDensityDistribution.lean) · [Distribution and sharp band bound](Green40DensityBandFrequency.lean) · [Class constants and endpoint formulas](REDUNDANCY-CLASS-DENSITY-LIMITS.md)

## Counting a redundancy interval

Let \(\ell(d)\) be the shortest length that admits redundancy \(d\), and let \(V_R(n)\) be the volume of a Hamming ball. On \([\ell(d),\ell(d+1))\) the optimum equals \(V_R(n)/2^d\). The lengths meeting the threshold therefore form a prefix. Its boundary is the first \(n\) with \(V_R(n)>x2^d\), clipped to the two ends of the interval. For fixed positive \(x\) the relative volume increment at this first crossing tends to one, which determines its limiting scale. [Volume threshold](Green40VolumeThreshold.lean) · [Exact finite prefix](Green40DensityCutIntervals.lean)

The increments \(\log(n+1)-\log n\) telescope on each prefix. In class \(j\), its limiting logarithmic mass involves the lower density \(C_j\) and the upper density \(2C_{j+1}\). Summation over the cyclically indexed classes gives the displayed mixture. The total error from replacing logarithmic increments by \(1/n\) is bounded by one, uniformly in the threshold and upper length. [Class limit](Green40ClassCutLimits.lean) · [Complete periods](Green40LogarithmicCutLaw.lean) · [Uniform harmonic error](Green40HarmonicDensityDistribution.lean)

On an interval of positive limiting relative width, the ordinary count grows with slope one along the prefix and stays constant on the rest. If an ordinary frequency \(p\) exists, evaluating it at the two ends and the cut forces \(p(1-p)=0\). Such an interval occurs in at least one class because a complete period asymptotically doubles the length. Vanishing logarithmic mass on consecutive complete periods gives ordinary density zero by bounding the unweighted count on each period and summing. Applying the same argument to the complement identifies the density-one case. [Count comparison](Green40NaturalPeriodCounts.lean) · [Dichotomy](Green40OrdinaryDensityDichotomy.lean) · [Endpoint criteria](Green40OrdinaryFrequencyCriteria.lean)

Davydov, Giulietti, Marcugini and Pambianco develop the supporting/filling distinction and the QM1 construction used in the class limits. The calculation here concerns the optimum over all binary linear covering codes at a fixed radius. Green's divergence questions concern growth as the radius tends to infinity and remain open. [Davydov et al., §§I–II](https://arxiv.org/pdf/0904.3835) · [Earlier logarithmic moments](LOGARITHMIC-DENSITY-MOMENTS.md)

## Verification

At radius one an integer calculation checked the exact finite cut and logarithmic increment for eight thresholds at each of four complete dyadic intervals (redundancies 8, 12, 16 and 18). At redundancy 18 the largest discrepancy between the observed harmonic frequency and the limiting formula was below \(6.5\times10^{-6}\).

Lean 4.33.1 independently replayed the ten new modules and checked 36 fresh named axiom reports. The verified dependency closure supplied 55 earlier modules and 214 reports. Five additional fresh reports accompanied a direct comparison with the pinned optimum, both Green 40 conjecture types, and the literal cardinality and harmonic frequencies. All reported axioms were among `propext`, `Classical.choice`, and `Quot.sound`. The focused replay target is **Green40ThresholdFrequencyEndpoints**. [Notebook replay](../README.md#replay)
