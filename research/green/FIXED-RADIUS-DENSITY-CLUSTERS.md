# Limit points of optimal binary linear covering densities

For a fixed radius \(r\), let \(D_N\) be the minimum density of a binary linear covering code of length \(N\), with the upstream Hamming ball and covering predicate. For every \(x\in[0,\infty]\),
\[
 x\text{ is a subsequential limit of }D_N
 \quad\Longleftrightarrow\quad
 f(r)\le x\le f_{\rm all}(r).
\]
For every positive radius, \(2f(r)\le f_{\rm all}(r)\). At radius one the endpoints are exactly one and two, so the factor two is sharp. At radius zero both endpoints are one. These statements use the pinned definitions of the infimum over covering subspaces and the length liminf and limsup. The question of divergence as the radius grows remains open. [Pinned Green 40](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/40.lean) · [Cluster interval](Green40DensityClusterInterval.lean)

Davydov, Giulietti, Marcugini and Pambianco distinguish lengths at which redundancy grows (supporting codes) from the intervening lengths (filling codes). Equations (1.5)–(1.6) and the calculation immediately before Open Problem 1 compare the density on either side of a redundancy increase through the ratio of Hamming-ball volumes. The binary factor-two inequality follows from that comparison. The proof below formalizes it for the pointwise minimum over all covering subspaces. The cluster-interval argument also follows densities through their upward crossings. [Linear nonbinary covering codes and saturating sets in projective spaces, §I](https://arxiv.org/abs/0904.3835)

Write \(V_r(N)\) for the volume of the Hamming ball and \(k_N\) for the largest feasible redundancy. The minimum density equals \(V_r(N)/2^{k_N}\) at every length, including zero. Padding the code by one free coordinate shows that \(k_N\) is nondecreasing. Using each syndrome as a parity-check column shows that \(k_N\to\infty\) for every positive radius. Counting supports by weight gives
\[
 (N+1-r)V_r(N+1)\le (N+1)V_r(N)\qquad(N\ge r).
\]
In particular \(V_r(N+1)/V_r(N)\to1\). [Optimal redundancy](Green40OptimalRedundancy.lean) · [Ball volume](Green40BallVolumeGrowth.lean)

At arbitrarily late redundancy increases, \(2D_{N+1}\le D_N V_r(N+1)/V_r(N)\). Taking a jointly convergent subsequence of predecessor and successor densities proves the factor-two bound, including extended-real endpoints. At any upward crossing of a prescribed interior level \(x\), the first density at or above \(x\) is at most \(xV_r(N+1)/V_r(N)\). Arbitrarily late crossings give a subsequence tending to \(x\). The endpoints are themselves cluster points. [One-coordinate changes](Green40DensitySteps.lean) · [Proof for all levels](Green40DensityClusterInterval.lean)

At radius two the interval is \([1,c^2]\), where \(c\in[\sqrt2,51/32]\) is the limiting even-dimensional binary two-basis coefficient. The lower endpoint uses the odd-redundancy construction derived from Kohlmeyer and Kruer and formalized by Faldor. The upper endpoint uses the preceding exact length-limsup theorem. [Radius specializations](Green40DensityEndpoints.lean) · [Radius-two upper endpoint](RADIUS-TWO-LENGTH-LIMSUP.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-40/paper/proof.pdf) · [Faldor’s registered proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000029)

## Checks

Independent enumeration computed the true covering radius of every binary subspace at lengths zero through seven and the minimum densities at radii zero through four. All 32,502 subspaces and 35 consecutive-length comparisons agreed with the finite formulas. An independent Lean 4.33.1 kernel replay covered the five new modules and 20 named axiom reports. Thirty-eight certified dependencies supplied 152 earlier reports. Five fresh reports accompanied the comparison with the pinned definitions. All reports used only `propext`, `Classical.choice`, and `Quot.sound`.
