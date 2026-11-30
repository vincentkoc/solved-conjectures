# Optimal binary covering lengths by redundancy class

Fix a positive radius \(R\). Let \(\ell_R(d)\) be the least length of a binary linear code of redundancy exactly \(d\) and covering radius at most \(R\). For \(0\le j<R\), define
\[
 L_j=\inf_{k\ge0}\frac{\ell_R(j+Rk)+R}{2^k},\qquad
 C_j=\frac{L_j^R}{R!\,2^j}.
\]
The normalized length \(\ell_R(j+Rk)/2^k\) converges to \(L_j\). The two density functions in the pinned problem satisfy
\[
 f(R)=\min_{0\le j<R} C_j,\qquad f_{\rm all}(R)=2\max_{0\le j<R} C_j.
\]
Thus the two varying-radius questions can each be expressed as divergence of an explicit extremum of finite-code infima. The values of those infima as \(R\) grows are open. [Pinned Green 40](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/40.lean) · [Length limit and infimum](Green40ResidueLengthLimits.lean) · [Endpoint formulas and both equivalences](Green40ResidueDensityEndpoints.lean)

## The finite lift

Davydov, Giulietti, Marcugini and Pambianco give the QM1 concatenating construction and the corresponding length inequality in Corollary 2.4. For binary codes and \(R\ge2\) their bound applies when \(2^m+1\ge\ell_R(d)\) under the starting-code conditions of the construction. The Lean proof uses the stronger size assumption \(N+R\le2^m\) and works for every positive radius, including one. If a length-\(N\) code admits redundancy \(d\), and \(m>0\) meets this size assumption, the proof constructs a code of length \((N+R)2^m-R\), redundancy \(d+Rm\), and radius at most \(R\). The construction is attributed to QM1. [Davydov et al., §II, Construction QM1 and Corollary 2.4](https://arxiv.org/pdf/0904.3835) · [Finite-field interpolation](Green40SyndromeColumnLift.lean) · [Binary code and length bound](Green40RedundancyLift.lean)

Give different field elements to the \(N\) parity-check columns and \(R\) dummy columns of value zero. A syndrome represented by fewer than \(R\) columns can now use exactly \(R\) distinct tags. The Vandermonde matrix on those tags is invertible, so the \(R\) field coordinates of the extended syndrome can be prescribed independently. Deleting the zero column in each dummy family gives the subtraction of \(R\). Applied to a fixed shortest seed, the shifted normalized lengths at every sufficiently large index are bounded above by the shifted seed length. This proves convergence to the infimum. Removing \(R/2^k\) preserves the limit.

## The endpoint calculation

The optimum redundancy grows by at most one from length \(N\) to \(N+1\). Deleting the last coordinate and quotienting by its syndrome costs at most one dimension. Consequently the redundancy is exactly \(d\) at \(\ell_R(d)\) and exactly \(d-1\) at \(\ell_R(d)-1\) for \(d>0\). The latter length may already support its own optimal code when consecutive thresholds are adjacent. [Threshold inversion and puncturing](Green40CapacityThresholds.lean)

For lengths \(\ell_R(j+Rk)\), the Hamming-ball volume divided by the syndrome-space size tends to \(C_j\). Immediately before those lengths the limit is \(2C_j\), since consecutive ball volumes have ratio tending to one. Every length lies between its current threshold and the next. Combining the bounds over the finitely many residues gives the two extrema. Davydov et al. distinguish supporting and filling lengths for code families in §I. Here the minimum runs over all binary linear codes at each prescribed redundancy. [Supporting limits](Green40SupportingClassDensities.lean) · [Predecessor limits](Green40FillingClassDensities.lean) · [Supporting and filling codes in §I](https://arxiv.org/pdf/0904.3835)

## Verification

Six independent finite tests over fields of orders two, four, and eight enumerated the syndromes representable by at most \(R\) distinct lifted columns. They covered every syndrome in all six spaces, ranging from 4 to 65,536 elements. The cases include radius four and a seed with no columns. Lean 4.33.1 independently replayed the seven new modules and audited 26 named declarations. Thirty-five dependency-closed modules supplied 146 previously audited reports. A fresh comparison against the pinned Green 40 declarations checked six additional axiom reports. Every report contained only `propext`, `Classical.choice`, or `Quot.sound`.

The Left to Solve index includes a proof comparing arbitrary and linear covers and a restriction to the radius-two value one. Those statements concern different predicates or a single radius. The live DeepMind, Open Math Agents, and personal repository searches found no matching formal residue-limit theorem. [Arbitrary-to-linear comparison](https://github.com/lefttosolve2/open-math-agents/pull/34026) · [Radius-two proof and attribution](https://github.com/lefttosolve2/open-math-agents/pull/24168)
