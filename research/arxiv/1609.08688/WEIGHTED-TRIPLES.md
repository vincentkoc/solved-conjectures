# An entropy test for two-increasing triples

Let \(F(n)\) be Gowers and Long's maximum length of a two-increasing sequence in \([n]^3\). In such a sequence, **every** earlier triple is strictly smaller in at least two coordinates than every later triple. The pinned conjecture \(F(n)\le(\sqrt n)^3\) for all \(n\) is equivalent to the following statement. On *each* finite two-increasing sequence choose *any* probability distribution \(P\) on its positions. Let \(P_0,P_1,P_2\) be its three coordinate distributions. Then
\[
  2H(P)\ \le\ H(P_0)+H(P_1)+H(P_2).
\]
Here \(H(P)=-\sum_x P(x)\log P(x)\), with \(0\log0=0\). The tests include real probabilities and zero-weight positions. The Lean statement `original_iff_probability_tests` compares against the literal type of the upstream conjecture. The inequality for every allowed support remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean) · [Probability tests](GowersLongProbabilityTests.lean)

## A finite certificate and its growth rate

For integer weights \(m_i\ge0\) of total mass \(k\), let \(d_{ja}\) be the total weight of letters with value \(a\) in coordinate \(j\). Define
\[
 C=\frac{k!}{\prod_i m_i!},\qquad
 C_j=\frac{k!}{\prod_a d_{ja}!},\qquad N=C_0 C_1 C_2 .
\]
There is a two-increasing sequence of length \(C^3\) in \([N]^3\). Thus \(\prod_{j,a}d_{ja}!>k!(\prod_i m_i!)^2\) gives a finite counterexample at this explicit \(N\). This is a conditional test. No weight vector satisfying the strict inequality is supplied. [Word classes](GowersLongPermutationClasses.lean) · [Factorial certificate](GowersLongFactorialObstruction.lean)

Put \(E=kH(P)\) and \(B=k\sum_j H(P_j)\) when \(P(i)=m_i/k\) and \(k>0\). If \(B>0\), then for **every** \(0\le e<3E/B\), **all sufficiently large** \(n\) satisfy \(F(n)>n^e\). In particular, if \(\Delta=2E-B>0\), one explicit exponent is \(3/2+3\Delta/(4B)\). The canonical unconditional bound \(F(n)\le n^2\) implies \(3E\le2B\). [Exponential rates](GowersLongWordRates.lean) · [All ambient grid sizes](GowersLongAllGridGrowth.lean) · [Quantified excess](GowersLongPositiveDefect.lean)

## Proof and prior work

Permute a word with the prescribed multiplicities and order the resulting words lexicographically. At the first differing letter two coordinate words increase. Rank-compress each coordinate projection and take the product of three cyclic permutations of this rectangular configuration. Each coordinate of the product takes at most \(N\) values, and the ordered product retains all \(C^3\) elements. A label-preserving bijection splits into independent bijections of its fibers, giving the three exact marginal multinomial coefficients. [Ordered projections](GowersLongCoordinateWords.lean) · [Cyclic product](GowersLongCyclicWordBox.lean) · [Fiber bijections](GowersLongWordFiberBijections.lean)

Repeat every letter \(r\) times. Stirling's formula gives \(\log C(r)/r\to E\) and \(\log N(r)/r\to B\). For \(eB<3E\) it also gives \(N(r+1)^e<C(r)^3\) eventually. An ambient grid between \(N(r)\) and the next crossing \(N(r+1)\) can hold that configuration. This argument needs no monotonicity of successive type-class sizes. Conversely, uniform weights on the positions of any sequence, together with \(H(P_j)\le\log n\), give the original bound. Integer multiplicities approximate arbitrary real probabilities by rounding, homogeneity and continuity at zero. [Repeated words](GowersLongRepeatedWords.lean) · [Entropy defect](GowersLongEntropyDefect.lean) · [Uniform-weight converse](GowersLongEntropyEquivalence.lean) · [Continuity](GowersLongWeightedDefect.lean)

Gowers and Long use products, coordinate cycling, and a continuous cuboid formulation. Their Lemma 1.7 already amplifies a violating unweighted sequence. The proof here counts individual joint and marginal word classes to obtain a factorial test and an exponent for each weighting on a given sequence. The relationship between entropy inequalities and product inequalities has a general formulation in the work of Carlen and Cordero-Erausquin. Loh's triangle-removal upper bound and the existing endpoint reductions concern different parts of the original problem. [Gowers–Long, sections 1–3](https://arxiv.org/pdf/1609.08688) · [Carlen–Cordero-Erausquin](https://arxiv.org/abs/0710.0870) · [Formal log-star bound](https://github.com/lefttosolve2/open-math-agents/pull/10944) · [Left to Solve](https://lefttosolve.com/p/Arxiv.1609.08688.maximalLength_le_strong) · [Endpoint reduction](https://github.com/lefttosolve2/open-math-agents/pull/102536)

Replay from the pinned Formal Conjectures checkout with `lake env python3 "$runner" GowersLongPositiveDefect`, where `runner` is the notebook's `scripts/replay-research`. The final module imports both the probability criterion and the all-grid exponent.

Lean 4.33.1 independently rebuilt and kernel-replayed the pinned host and all 19 notebook modules. All 43 fully qualified declaration reports contained only standard Lean axioms.
