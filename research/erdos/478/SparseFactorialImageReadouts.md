# Reading the factorial image from one sparse sample

For a prime \(p\), let \(A_p=\{i!\bmod p:1\le i<p\}\). There is an explicit score \(Z_p(J)\) computed from the multiplicities seen on **one** random subset \(J\subseteq[1,p)\). Retain indices independently at the prescribed rate \(s_p\). Both \(s_p\) and the probability that \(|J|/p\) exceeds any fixed positive threshold tend to zero. For every \(\varepsilon,\eta>0\), all sufficiently large \(p\) satisfy
\[
 \Pr\bigl(|Z_p(J)-|A_p|/p|\ge\varepsilon\bigr)<\eta .
\]
In particular the canonical prime-filter limit with any candidate value \(c\) holds exactly when \(Z_p(J)\) converges in probability to \(c\) along the same primes. The case \(c=1-1/e\) leaves the limiting value open. The law chooses the mask independently of the factorial values. The score only reads retained values. [Prime-filter equivalence](Erdos478SparseObservationCriterion.lean) · [Exact sparse read count and accuracy](Erdos478RandomFactorialReadCounts.lean) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Many moduli and intervals on the same mask

Choose positive integers \(m,T\) with \(2^{20m^3}\le T\). Draw one mask on \([1,T^4]\) at rate \(1/m\). At every modulus \(2\le p\le T^4\) and every interval \(I=[a,a+h)\subseteq[1,T^4+1)\) with \(h\ge T^2\), compute the unnormalized score on \(J\cap I\). The probability that **any** score has absolute image-size error at least \(2^{1-m}h\), or any query reads at least \(2h/m\) indices, is at most
\[
  3(T^4+1)^3 e^{-T}.
\]
Queries may be chosen after the mask is drawn. For large \(T\) a single good mask therefore exists. The random guarantee holds without knowing the unobserved labels or testing whether a drawn mask is good. Choosing the greatest \(m\) with \(2^{20m^3}\le T\) gives a rate of order \((\log T)^{-1/3}\). For the full positive interval take \(T=\lfloor\sqrt{p-1}\rfloor\). [Uniform theorem](Erdos478SparsePrimeImageEstimator.lean) · [Precision and index range](Erdos478SparseObservationFrames.lean)

## The estimator

For positive \(k,m\) write \(q=1-k^{-2}\), \(D=2km\), and
\[
 P(z)=\bigl(U_{2k}(z)/(2k+1)\bigr)^m=\sum_{j=0}^D a_j z^j.
\]
Choose \(s>0\) with \(s\le1\) and \(D(1-q)\le s\). For a residue observed \(r\) times assign it the score
\[
  1-\sum_j a_j\left(1-\frac{1-q^j}{s}\right)^r .
\]
Sum over the observed residues. A residue with no observations would contribute zero since \(P(1)=1\). For a true fiber of size \(b\), the binomial generating function makes its expected score exactly \(1-P(q^b)\). For \(b>0\), the trigonometric identity for \(U_{2k}\) bounds \(|P(q^b)|\) by \(2^{-m}\). This controls the bias by \(2^{-m}\) times the true image size, uniformly over all multiplicity profiles. [Chebyshev cutoff](Erdos478ThinningExtrapolationKernel.lean) · [Observed score and coefficient bound](Erdos478SparseMaskReadout.lean) · [Exact expectation](Erdos478FiberScoreExpectations.lean)

A positive-coefficient majorant for the Chebyshev recurrence gives \(\sum_j|a_j|\le3^D\). All score bases lie in \([0,1]\), so toggling one index changes its one residue's score by at most \(3^D\). Splitting the explicit Bernoulli powerset sum at each index yields a bounded-difference tail. Set \(k=2m^2,\ s=1/m\). For any labelled population of size \(h\), the probability of absolute error at least \(2^{1-m}h\) is at most \(2\exp(-h/2^{20m^3})\). Projecting the mask onto any interval preserves its Bernoulli law. Summing this bound and the sample-size bound over the finite query family proves the simultaneous result. [Single-index variation](Erdos478SingleIndexScoreChanges.lean) · [Single-sample probability](Erdos478MaskObservationSchedules.lean) · [Shared-mask concentration](Erdos478SimultaneousMaskGuarantee.lean)

Estimating the number of colors or unseen species from sparse observations has a substantial literature. Wu and Yang use polynomial approximation for the distinct-elements problem. Orlitsky, Suresh and Wu analyze smoothed extrapolation in several sampling models, including Bernoulli products. The preceding bound uses a polynomial in the missing probabilities at several lower retention rates, all scored from the same observed histogram. Its application here gives simultaneous moderate-error access to the literal factorial-image statistic. The notebook's earlier short-profile decoder instead takes exact collision-free counts aggregated over all subsets and returns an exact histogram. Historical priority or optimality of the present estimator is unestablished. [Wu–Yang](https://ems.press/journals/msl/articles/15413) · [Orlitsky–Suresh–Wu](https://arxiv.org/abs/1511.07428) · [Exact-count decoder](ShortFactorialProfileRecovery.md)

## Replay

Run the notebook's focused replay for **Erdos478SparseObservationCriterion** in the pinned Formal Conjectures Lake environment. Lean 4.33.1 independently checked 21 notebook modules with 23 direct imports. All 17 new objects reproduced their development hashes. Both named axiom audits agreed on 99 new declarations, 15 prior declarations and the canonical host. The 17 typed comparison fixtures passed. Only the separately compared original conjecture uses its placeholder axiom.
