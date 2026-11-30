# Radius-two covering density over all binary lengths

Let \(b_d\) be the minimum cardinality of an ordinary two-basis of \(\mathbb F_2^d\), and let \(c=\lim_{m\to\infty}b_{2m}/2^m\). For the pinned Green 40 length-limsup definition,
\[
 f_{\rm all}(2)=c^2,\qquad 2\le f_{\rm all}(2)\le \frac{2601}{1024}.
\]
The parity limit theorem gives \(\sqrt2\le c\le51/32\). The numerical upper coefficient comes from Davydov, Marcugini, Pambianco and Wu. The value of \(c\) within this interval remains undetermined. This result treats the fixed radius two. The upstream all-lengths question concerns divergence as the radius goes to infinity. [Pinned Green 40](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/40.lean) · [Parity limits](MULTIPLE-BASES-IN-ABELIAN-POWERS.md) · [Davydov, Marcugini, Pambianco and Wu](https://arxiv.org/abs/2609.16078) · [Lean theorem](Green40AllLengthsRadiusTwo.lean)

## Exact finite threshold

A binary linear code of length \(N\), redundancy \(d\) and covering radius at most two exists exactly when \(b_d\le N+1\). In the forward direction, the quotient map sends zero and the \(N\) coordinate vectors onto a two-basis of the quotient. A vector of Hamming weight at most two is exactly a sum of two such letters. In the reverse direction, translate a minimum two-basis to contain zero and take its other elements as parity-check columns. Zero columns supply any additional length. Each construction uses the literal upstream Hamming ball and covering predicate. [Hamming ball](Green40RadiusTwoBall.lean) · [Parity-check correspondence](Green40CodeBasisThreshold.lean)

Write \(B(N)=1+N+\binom N2\) and let \(d\) be the largest index with \(b_d\le N+1\). The exact minimum density at length \(N\) is \(B(N)/2^d\). Indeed, the density of any covering subspace equals the ball volume divided by the number of quotient elements, and the finite threshold characterizes all attainable redundancies. [Finite density formula](Green40PlateauDensity.lean) · [Largest feasible redundancy](Green40RedundancyCutoff.lean)

## Passing to the length limsup

Just before the threshold in dimension \(d+1\), the cell with redundancy \(d\) has upper envelope \(B(b_{d+1})/2^d\). For even \(d=2m\) this tends to two, by the all-odd estimate \(b_{2m+1}/2^{m+1}\to1\). For odd \(d=2m+1\) it tends to \(c^2\). Both parities therefore bound the limsup above by \(c^2\). At length \(N=b_{2m+2}-2\), redundancy \(2m+2\) is excluded, and \(B(N)/2^{2m+1}\to c^2\). These lengths prove the matching lower bound. [Endpoint limits](Green40ThresholdPeaks.lean) · [All-odd basis sizes](ODD-BINARY-BASIS-OPTIMUM.md)

Kohlmeyer and Kruer proved the separate length-liminf equality \(f(2)=1\) by constructing sparse asymptotically optimal covering codes. Faldor formalized their construction. It enters the present proof through the all-odd basis theorem. The length function used in the covering-code literature fixes redundancy and minimizes length. [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-40/paper/proof.pdf) · [Faldor’s registered proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000029) · [DeepMind record](https://github.com/google-deepmind/formal-conjectures/pull/8409)

## Checks

An independent enumeration generated all 32,502 binary subspaces of lengths zero through seven in reduced row-echelon form. It computed the covering radius-two condition by adding the Hamming ball to each subspace, and compared the attainable redundancies and exact minimum densities with the finite formula. Direct subset search gave \(b_0,\ldots,b_4=1,2,3,5,6\). Counting distinct unordered pairs excluded every higher redundancy in those lengths.

Independent replay at Lean 4.33.1 checked six new modules and 17 named axiom reports. Thirty-two dependency modules matched certified receipts covering 135 earlier reports. Five fresh reports accompanied the source comparison. The audit used only `propext`, `Classical.choice`, and `Quot.sound`.
