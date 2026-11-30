# Every translate cover expands on every sparse power slice

Fix \(0<\theta\le1/2\). In a finite abelian group of order \(N\), choose \(A\) uniformly from the \(k=\lfloor N^\theta\rfloor\)-element subsets. Set \(h=\lfloor N^{1-\theta}\rfloor\). Choose an integer \(r\ge1\) and \(d>0\) satisfying
\[
 d+\frac{1-\theta}{r}<\theta.
\]
For every \(R>0\) and every sufficiently large \(N\), with probability at least \(1-N^{-R}\), **all** covering sets \(T\) with \(A+T=G\) satisfy
\[
    |T+S|>h\,(d\log N)^{1/(2r-1)}
    \qquad\text{for every }S\subseteq G,\ |S|\ge h.
\]
There is no restriction on \(|T|\). Both \(T\) and \(S\) may depend on \(A\). Parameters exist for every positive \(\theta\) in the source range. For example, at \(\theta=1/4\), take \(r=4\) and any \(d<1/16\). In particular, for any fixed real \(D\), even one pair with \(|T+S|\le Dh\) has probability at most \(N^{-R}\) eventually. The earlier logarithmic lower bound above \(\theta=1/3\) remains stronger in its range. [Probability and parameter theorems](Green39AllPowerExpansion.lean) · [Logarithmic bound above one third](SPARSE-POWER-TRANSLATE-COVERS.md)

DeepMind's power variant asks for an adaptive cover with \(\lfloor Cp^{1-\theta}\rfloor\) centres in a prime cyclic group. Requiring a witness within this same cap to expand every test set as above decreases the exact cover proportion by at most \(p^{-R}\) eventually. Its limit-one assertion is therefore equivalent to the strengthened assertion for **every** \(0<\theta\le1/2\), with the same \(C\) working for every admissible pair \(r,d\). Whether these covers exist with probability tending to one remains open. [Source equivalence](Green39AllPowerSource.lean) · [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [Correction to the centre scale](https://github.com/google-deepmind/formal-conjectures/pull/4183)

## A finite description of the centres

Translate \(T\) so that \(0\in T\) and select exactly \(h\) elements of \(S\). Neither change destroys coverage or increases the mixed sumset size. Write \(\Sigma_j(X)\) for sums of subsets of \(X\) with at most \(j\) elements, including the empty sum. Maximize \(X\subseteq T\) subject to all its subset sums of length at most \(r\) being distinct. If adjoining \(t\) creates a collision, \(t\) must occur in exactly one of the two sums, since otherwise cancellation leaves a collision in \(X\). Hence
\[
  T\subseteq B_X=\Sigma_r(X)-\Sigma_{r-1}(X).
\]
Writing \(K=|S+T|/h\), injectivity on the subsets of size exactly \(r\) and the Plünnecke–Ruzsa inequalities give
\[
 \binom{|X|}{r}\le |rT|\le K^r h,\qquad
 |B_X|\le |rT-(r-1)T|\le K^{2r-1}h .
\]
Thus \(X\) alone specifies another set of centres that still covers with \(A\). This uses maximality of a finite set, cancellation and Mathlib's Plünnecke–Ruzsa theorem. The use of maximal dissociated sets to describe structured sets has a longer history. [Maximal short-sum sets](Green39RestrictedSumGenerators.lean) · [Two size bounds](Green39RestrictedSumVolumes.lean) · [Petridis](https://arxiv.org/abs/1101.3507) · [Related work on additive dimension](https://doi.org/10.1017/S1446788715000324)

## Counting the possible descriptions

Choose \(d<b\) and a real \(u\) with \((1-\theta)/r<u<\theta-b\). For \(K=(d\log N)^{1/(2r-1)}\), the binomial estimate gives \(|X|\le\lceil N^u\rceil+r\) eventually. There are at most \(\exp(6N^u\log N)\) possible descriptions and each \(B_X\) has size at most \(dN^{1-\theta}\log N\). The uniform-slice form of Newman's fixed-set estimate supplies a penalty of at least \(N^{\theta-b}/\log N\) in the negative exponential. This dominates the description count and every power of \(N\). The bound holds on the uniform fixed-cardinality slice directly, without requiring an additional typicality condition on \(A\). [Finite probability inequality](Green39RestrictedSumCatalogue.lean) · [Description count](Green39GeneratorBudgets.lean) · [Uniform-slice estimate](Green39NewmanSliceTail.lean) · [Bollobás–Janson–Riordan, Remark 4.3](https://arxiv.org/pdf/0910.3815#page=10)

## Verification

Lean 4.33.1 independently replayed six new modules with 15 named axiom reports. The import closure reused 69 certified modules with 129 reports. A separate elaboration checked the exact canonical power variant, both floor conventions and the strengthened quantifiers against the original pinned source, with six further reports. All reported axioms were standard. The audit checked 282 upstream source blobs and 1,405 object components.

Exhaustive integer checks exercised 13,488 maximal subsets and 1,480,768 volume comparisons at \(r=1,2,3,4\) across eight group presentations, including \((\mathbb Z/2)^3\) and \((\mathbb Z/3)^2\). The live duplicate check covered DeepMind, Left to Solve and Open Math Agents. Burntgogi's result concerns the separate \(1.01\) variant. Codex assisted with formalization and verification. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [Separate variant](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [Replay instructions](../README.md#replay)
