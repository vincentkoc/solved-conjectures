# Logarithmic sampling of factorial residues

Let \(p\) range over primes and \(A_p=\{i!\bmod p:1\le i<p\}\). Observe each factorial value independently with a prescribed probability \(s(p)\), eventually in \([0,1/2]\). If \(s(p)\log p\to\infty\), the normalized score below differs from \(|A_p|/p\) by \(o(1)\) in probability. For every real \(c\), convergence in probability of the score to \(c\) is equivalent to the **literal canonical limit** \(|A_p|/p\to c\). The theorem leaves the proposed value \(1-1/e\) open. With \(s(p)=\log\log p/\log p\), the mean read count is exactly \((p-1)s(p)\), and the read fraction tends to zero in probability. The rate and precision use the modulus alone. [Canonical equivalence](Erdos478LogarithmicImageCriterion.lean) · [Explicit vanishing rate](Erdos478IteratedLogFactorialReads.lean) · [Pinned Erdős 478](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

For fixed \(m\ge1\) and all sufficiently large integer moduli \(p\), take \(k=\lfloor\log_{1024}\lfloor\sqrt{p-1}\rfloor\rfloor\) and \(s=m/k\). Except with probability at most \(3(T^4+1)^3e^{-T}\), \(T=\lfloor\sqrt{p-1}\rfloor\), the absolute normalized error is below \(2^{1-m}\) and the number of reads is below \(8m(\log 1024)p/\log p\). Thus fixed accuracy takes \(O_m(p/\log p)\) sampled factorial values. The earlier Chebyshev readout required the range parameter to exceed \(2^{20m^3}\) at rate \(1/m\). [Fixed-accuracy read count](Erdos478FixedAccuracySampleCounts.lean) · [Earlier estimator](SparseFactorialImageReadouts.md)

## The score and its bias

For retention probability \(0<s\le1/2\), put \(a=1-s\) and use the binomial weights of \(L\sim\operatorname{Bin}(k,1-a^2)\). For a label observed \(h\) times its score is
\[
  1-(-a/s)^h\Pr[L\ge h].
\]
Sum over the observed labels. The probability in this formula is a deterministic coefficient. An unobserved label has score zero, and a single label can have negative score. Efron–Thisted smoothing and the smoothed Good–Toulmin estimators of Orlitsky, Suresh and Wu are precedents. Wu and Yang study distinct elements under several finite-population sampling models and give logarithmic sampling bounds. The application here is to one common mask for many factorial-image queries and to the canonical prime-filter statistic. No factorial-specific optimality claim is made. [Score](Erdos478SmoothedSupportScores.lean) · [Orlitsky–Suresh–Wu](https://doi.org/10.1073/pnas.1607774113) · [Wu–Yang](https://ems.press/journals/msl/articles/15413)

For true multiplicity \(b>0\), the expected deficit of the score from one is \(a^b\mathbb E[(-1)^L\binom{b-1}L]\). To bound it, write \(x_n=a^n\mathbb E[(-1)^L\binom nL]\). Increasing the smoothing degree once applies \(a\) times the filter with state \(v_0=0\), \(v_{n+1}=x_n+av_n\), output \(y_n=ax_n-(1-a^2)v_n\). The identity
\[
 y_n^2+(1-a^2)v_{n+1}^2=x_n^2+(1-a^2)v_n^2
\]
gives contraction on every finite prefix. The bias of a size-\(b\) fiber is at most \(a^{k+1}\sqrt b\). Hence a population of \(N\) indices with \(D\) distinct labels has absolute support bias at most \(a^{k+1}\sqrt{ND}\). Changing one read changes the aggregate score by at most \(2\cdot3^k\). [Filter identity](Erdos478LosslessScalarFilter.lean) · [Binomial recurrence](Erdos478BinomialResidualRecurrence.lean) · [Finite-population bias](Erdos478SmoothedPopulationBias.lean) · [Influence](Erdos478SmoothedScoreInfluence.lean)

## One mask across moduli and intervals

Take positive \(m,k\) with \(2m\le k\), \(m/k\le s\le1/2\) and \(T\ge1024^k\). One Bernoulli mask on \(\{1,\ldots,T^4\}\) works simultaneously for every integer modulus \(2\le p\le T^4\) and every positive interval of length \(H\ge T^2\) inside that range. Outside a single exception of probability at most \(3(T^4+1)^3e^{-T}\), each score estimates that interval's full factorial image to absolute error below \(2^{1-m}H\) using fewer than \(2sH\) reads. This finite statement and the single-population bounds apply without primality. The sample size measures inspected labelled factorial values. [Common query theorem](Erdos478LogarithmicFactorialReadout.lean) · [Calibration](Erdos478CalibratedFactorialSupportSamples.lean)

## Replay

Run the notebook’s focused replay for **Erdos478IteratedLogFactorialReads** in the pinned Formal Conjectures Lake environment. The independent Lean 4.33.1 run checked 39 notebook modules with 51 direct imports. All 18 new Lean objects reproduced their development hashes. Identical named axiom audits cover 84 new declarations, 15 prior declarations and the separately compared original conjecture. All 17 typed comparison fixtures passed. The original conjecture retains its upstream placeholder.
