# Hyperplane popularity at intermediate densities

For \(A\subseteq\mathbb F_2^n\), let \(r_A(z)=|\{x\in A:z+x\in A\}|\). Write \(G_n(\varepsilon)\) for the largest integer \(M\) such that every set of density at least \(1/2-\varepsilon\) has a linear subspace of codimension at most one on which every direction has at least \(M\) ordered representations. Define \(R_n(\varepsilon)=2nG_n(\varepsilon)/2^n\). The baseline at half density satisfies \(R_n(0)\to1\). [Extremum and attainment](intermediate-popularity-response/Green51DensityPopularityValue.lean) · [Half-density limit](ALL-DIMENSION-POPULARITY.md)

Let \(x_n=\sqrt n\,\varepsilon_n>0\). Assume \(x_n\to0\) and \((\lfloor\log_2 n\rfloor+1)/(nx_n)\to0\). For every \(a<\sqrt{2\pi}\) and every \(b>5\sqrt2\), all sufficiently large dimensions satisfy
\[
 a<\frac{1-R_n(\varepsilon_n)}{x_n}<b.
\]
Thus the loss from the leading count \(2^n/(2n)\) has order \(x_n\) as a fraction of that count throughout \(\log n/n^{3/2}\ll\varepsilon_n\ll1/\sqrt n\), with both comparisons understood as little-o. The leading constant is open. The [strict critical threshold](CRITICAL-POPULARITY-LOSS.md) treats the lower boundary of this range. [Intermediate-density theorem](intermediate-popularity-response/Green51IntermediateDensityResponse.lean.in)

For fixed \(c>0\), or for any sequence with \(\sqrt n\,\varepsilon_n\to c\), the same construction gives
\[
 \limsup_{n\to\infty}R_n(\varepsilon_n)
 \le \max(0,1-\sqrt{2\pi}\,c).
\]
The earlier robust hyperplane bound gives the lower envelope \(\max(0,1-2\sqrt2\,c)\) at this scale. The exact density for an ordinary sumset to contain a linear hyperplane is known. [Upper envelope](intermediate-popularity-response/Green51ScaledDensityResponse.lean) · [Earlier positive tradeoff](NEAR-HALF-HYPERPLANES.md) · [Ordinary threshold](HYPERPLANE-THRESHOLD.md)

For the construction put \(s=2(\lfloor\log_2 n\rfloor+1)+(n\bmod2)\), \(m=n-s\), \(Q=2^s\), and \(c_m=2^{-m-1}\binom{m}{m/2}\). Use \(K\) coordinate sections per data coordinate and \(Q-mK\) strict Hamming sections. The ceiling \(K=\lceil\max(0,1-\varepsilon/c_m)Q/m\rceil\) keeps the density loss at most \(\varepsilon\) whenever \(m c_m\le\varepsilon Q\). Each hyperplane contains a direction with at most \(K2^{m-1}\) ordered representations. Since \(Q\ge n^2\) and \(\sqrt n\,c_m\to1/\sqrt{2\pi}\), both the ceiling and the \(s\) reserved coordinates contribute a vanishing relative error in the stated range. A separate integer calculation checked 3,640 allocations and their exact density and representation inequalities. [Rounding](intermediate-popularity-response/Green51MixtureRounding.lean) · [Construction](intermediate-popularity-response/Green51MixedDensityResponse.lean)

In the opposite direction the folded-section bias inequality gives the finite lower bound \(2(n+1)G_n(\varepsilon)/2^n\ge1-5\sqrt{2n+3}\,\varepsilon\) for every \(n\) and every \(\varepsilon\ge0\). Applying this estimate and the constructed inputs to the attained integer extremum yields the two sides of the shortfall bound. The lower proof uses the ternary separator of Jensen Kohlmeyer and Liam Kruer through Maxence Faldor's formalization and the signed section estimate in the [critical density theorem](CRITICAL-POPULARITY-LOSS.md). The unrestricted Green 51 value remains open. [Finite lower bound](intermediate-popularity-response/Green51DensityResponseLower.lean.in) · [Finite shortfall bounds](intermediate-popularity-response/Green51IntermediateShortfall.lean.in)
