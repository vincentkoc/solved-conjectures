# Logarithmic moments of optimal binary covering density

For a fixed positive radius \(R\), let \(D_R(n)\) be the pinned Green 40 minimum density over binary linear covering subspaces of length \(n\), viewed as a real number. The logarithmic mean exists and satisfies
\[
 \lim_{N\to\infty}\frac1{\log N}\sum_{1\le n<N}\frac{D_R(n)}{n}
 = \frac{1}{R\log 2}\sum_{j=0}^{R-1} C_j \ \ge\ \frac1{\log 2}.
\]
The \(C_j\) are the limiting densities at the least lengths for redundancy \(j+Rk\). Radius one attains the lower bound. The weight \(1/n\) gives a fixed interval on the logarithmic length scale the same asymptotic weight wherever it occurs. In Lean the sum starts at zero, whose summand is zero by real division. [Mean theorem](Green40LogarithmicMomentLaw.lean) · [Definitions of the class densities](REDUNDANCY-CLASS-DENSITY-LIMITS.md) · [Pinned Green 40](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/40.lean)

More generally, for each positive integer \(m\),
\[
 \lim_{N\to\infty}\frac1{\log N}\sum_{1\le n<N}\frac{D_R(n)^m}{n}
 =\frac{2^m-1}{m R\log 2}\sum_{j=0}^{R-1} C_j^m.
\]
Each \(C_j\ge1\) by the sphere bound. Hence every moment is at least \((2^m-1)/(m\log 2)\), and radius one attains them all. These are fixed-radius results. Green’s questions ask whether the length liminf and limsup diverge as the radius grows. [Exact moments and sharpness](Green40LogarithmicMomentLaw.lean) · [Class lower bounds](Green40LogarithmicScale.lean)

## Summing over a redundancy interval

Write \(\ell(d)\) for the least length admitting redundancy \(d\), \(V_R(n)\) for the volume of the Hamming ball, and \(s=Rm\). The cumulative sum of \(V_R(n)^m/n\) up to length \(X\) is asymptotic to \(X^s/(s(R!)^m)\). The proof compares its terms to binomial coefficients and sums them using the hockey-stick identity. [Volume asymptotic](Green40HarmonicVolumeMoments.lean)

Let \(B_d=2^{-md}\sum_{n<\ell(d)}V_R(n)^m/n\). Throughout \(\ell(d)\le n<\ell(d+1)\) the optimal redundancy equals \(d\). The contribution to the moment over this interval is exactly \(2^m B_{d+1}-B_d\). Along \(d=j+Rk\), the boundary value \(B_d\) tends to \(C_j^m/(Rm)\). Summing complete periods and taking Cesàro means gives the displayed constant at lengths \(\ell(Rk)\). Since \(\log\ell(Rk)/k\to\log 2\), monotonicity of the cumulative sum extends the result to every length. [Finite identity](Green40HarmonicSupportingValues.lean) · [Complete periods](Green40HarmonicPeriodSums.lean) · [Interpolation between periods](Green40LogarithmicScale.lean)

Davydov, Giulietti, Marcugini and Pambianco distinguish supporting and filling lengths and analyze subsequential extremal densities for code families. The preceding notebook formalization uses their QM1 construction for the minimum lengths over all binary linear codes. This calculation uses those class limits to average over lengths. [Davydov et al., §§I–II](https://arxiv.org/pdf/0904.3835) · [Finite lift and endpoint formulas](REDUNDANCY-CLASS-DENSITY-LIMITS.md)

## Verification

A direct enumeration for radius one summed \(((n+1)/2^d)^m/n\) at every length \(2^d-1\le n<2^{d+1}-1\), for \(d=6,10,14,18\) and \(m=1,2,3,4\). In each case the error from the limiting period contribution \((2^m-1)/m\) decreased at each tested scale. At the largest scale the four absolute errors were below \(4.5\times10^{-6}\). Lean 4.33.1 independently replayed all five new modules and checked 16 fresh named axiom reports. Fifty dependency-closed modules supplied 198 earlier reports. Five additional reports accompanied a fresh comparison with the pinned Green 40 definitions and conjecture types. All audited declarations used only `propext`, `Classical.choice`, and `Quot.sound`.
