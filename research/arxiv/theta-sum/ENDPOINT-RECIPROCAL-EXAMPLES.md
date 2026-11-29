# Large short reciprocal sums inside the theta window

For arbitrarily large square lengths \(N\), there are primes \(p\equiv1\bmod8\) satisfying
\[
 N^2<p,\qquad 32(\log N)^2\le\log p\le131072(\log N)^2
\]
and integers \(1\le j<\sqrt N\) for which
\[
 \left|\sum_{d=1}^N e_p\!\left(\frac{j}{4d}\right)\right|
 >\frac{\sqrt N}{16}\exp\!\left(\frac{\log N}{32\log\log N}\right).
\]
The numerator \(j/4\) is nonzero in the prime field. The length satisfies the theta witness bounds \(\exp(\sqrt{\log p}/512)\le N<\sqrt p\). The gain exceeds every fixed power of \(\log N\) eventually; the notebook also proves the exact quantified logarithmic-power statement for the original prime-field and horizontal sums. The displayed lower bound grows more slowly than the \(N/(2^{28}\log N\log\log N)\) witness required by a small original \(S(p)\). This construction establishes an obstruction to a pointwise square-root estimate in the required parameter range. The quadratic-window assertion leaves their theta signs unspecified. The growing-scale result below controls both sign and frequency of occurrence in a wider window. [Explicit prime-field examples](ThetaEndpointReciprocalGain.lean) · [Logarithmic powers](ThetaEndpointReciprocalExamples.lean) · [Original theta witness](HORIZONTAL-OBSTRUCTION.md)

There are also many large multipliers at the same prime. Set \(E=\exp(\log N/(32\log\log N))\). For the constructed sequence, at least \(E/32\) distinct integers \(1\le j<\sqrt N\) give a prime-field wave larger than \(E\sqrt N/32\). For each kernel frequency \(i\), a nonzero difference \(|i-l|\) occurs at most twice. The remaining frequencies have norm at most \(N\). Keeping this multiplicity in the positive-kernel upper bound gives the count. [Finite multiplier count](ThetaEndpointFrequencyCount.lean) · [Prime-field multiplicity](ThetaEndpointReciprocalMultiplicity.lean)

The large signal survives a second restriction. At each constructed prime, for **every** pair of integers \(Q,H\ge0\) with \(64Q(2H+2)\le E\), some \(1\le j<\sqrt N\) has
\[
 \left|\sum_{\substack{d\le N\\d\ \text{outside the flagged arcs for }(j,Q,H)}}
 e_{4d}(-j\bar p)\right|>\frac{E\sqrt N}{64}.
\]
This includes \(Q,H\) growing as any fixed powers of \(\log N\). To see why the deletion is affordable, put \(D=\sqrt N\). Rows \(d\le QD\) cost at most \(QD^2\) across all multipliers \(j<D\). For each larger \(d\) and fixed pair \((q,v)\) with \(1\le q\le Q,\ |v|\le H\), there is at most one such \(j\): two would satisfy \(d\mid q(j-j')\) and \(|q(j-j')|<d\). The total number removed across \(j<D\) is at most \(Q(2H+2)N\). The positive kernel gives a first-moment lower bound \(2^tN/16\) before deletion. This proves the assertion for the same horizontal wave and the same flagged-arc predicate as in the small-theta-value reduction. [Average deletion cost](ThetaHorizontalArcAverage.lean) · [First moment](ThetaEndpointFirstMoment.lean) · [Retained-wave theorem](ThetaEndpointTrimmedExamples.lean) · [Prime rational-arc obstruction](HORIZONTAL-PRIME-MINOR-ARCS.md)

## Kernel replay

Independent Lean 4.33.1 replay checked 190 modules, including the 189 notebook sources and the pinned DeepMind source. All 656 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Simultaneous waves at primes with positive theta sums

For each sufficiently large fixed endpoint index \(b\) and every \(\varepsilon>0\), the primes for which
\[
 S(p)>\tfrac14p\log p,\qquad \left|S(p)/(p\log p)-\tfrac12\right|<\varepsilon
\]
and the retained-wave inequality above holds **at every endpoint \(N_a\), \(J\le a\le b\)** have divergent reciprocal sum. The initial index \(J\) is absolute. This assertion has no external prime-counting premise in Lean. For each fixed \(b\), the progression \(p\equiv1\bmod q_b\) aligns every packet, where \(q_b=8n_b N_b^2 2^{y_b}(\prod_{a\le b}N_a)^2\). The notebook's fixed-class theorem supplies the divergent sum, and \(32\log^2N_b\le\log q_b\le16384\log^2N_b\). [Nested progression](ThetaEndpointNestedProgression.lean) · [Reciprocal mass and alignment](ThetaPositiveWaveProgressions.lean) · [Fixed-class prime theorem](PRIME-PROGRESSIONS.md)

There is a quantitative count when the endpoint grows with the observation height. Write \(s(X)=\log X/[2^{28}(1+\log\log X)]\). For every \(\varepsilon>0\) and all sufficiently large integer \(X\), there is an index \(b\), eventually above any prescribed index, with \(16384\log^2N_b\le s(X)<262144\log^2N_b\). At least \(X^{1-\varepsilon}\) primes \(\sqrt X<p\le X\) in the **same** class \(1\bmod q_b\) satisfy the simultaneous wave inequalities at every scale \(J\le a\le b\), the positive lower bound above, and
\[
 \left|S(p)/p-\tfrac12\log p\right|<A(1+\log\log p)^2
\]
for one absolute \(A>0\). They comprise at least half of **all** primes through \(X\) in this class. Their number is at least \(cX\log q_b/(\sqrt{q_b}\,\varphi(q_b)\log X)\) for an absolute \(c>0\). The formal quantitative transfer takes Maynard's ordinary lower bound on primes in progressions as an explicit hypothesis. It is a count in one moving progression. Both the progression and the loss in the count depend on the scale. [Exact count and quantifiers](ThetaPositiveWaveSupply.lean) · [Finite retention bound](ThetaUpperClassRetention.lean) · [Coverage of every large height](ThetaWaveHeightScales.lean) · [Maynard, preprint Theorem 2](https://arxiv.org/pdf/1201.1777)

Conversely, at every sufficiently large prescribed endpoint \(N_b\) the same ordinary input gives a positive centered prime with simultaneous waves at \(J\le a\le b\) and \(32v^2\le\log p\le2^{50}v^2(1+\log v)\), \(v=\log N_b\). The extra \(1+\log v\) records the range in which the centered theta exceptional set fits inside a moving reduced class. These positive examples exceed square-root cancellation by more than any logarithmic power. Their amplitudes remain below the near-linear obstruction required for a small \(S(p)\). [Prescribed endpoint and prime height](ThetaPositiveWaveWindow.lean)

## Squarefree divisors and a positive kernel

Set \(t=2^a,\ U=32(a+1)t,\ y=U^2,\ D=U^t,\ N=D^2\). For all sufficiently large \(a\), the elementary prime-count lower bound gives \(\pi(y)\ge4tU\). Each \(t\)-element subset of primes up to \(y\) yields a distinct divisor of \(n=\prod_{\ell\le y}\ell\) at most \(N\). Hence \(\#\{d\le N:d\mid n\}\ge(2U)^t=2^tD\). This gain at the square-root exponent uses the single product of distinct primes and a lower bound on a binomial coefficient. [Squarefree endpoint](ThetaSquarefreeEndpoint.lean) · [Subset injection](ThetaPrimorialSmallDivisors.lean)

Choose \(p\equiv1\bmod 8nN^2 2^y\). For \(d\mid n\) the horizontal phase at multiplier \(i\) is \(e_{4d}(-i)\). For \(d\ge4D\) each of the first \(D\) such phases has real part at least \(1/2\). The squared modulus of their sum is at least \(D^2/4\). At most \(4D\) divisors are discarded. Summing the nonnegative squared moduli over all rows and expanding over the two frequencies bounds the diagonal by \(DN\). The off-diagonal contains the original horizontal waves at differences of magnitude less than \(D\). At least one has norm greater than \(2^tD/8\). Additive reciprocity changes the corresponding prime-field wave by at most \(2\). [Positive kernel](ThetaHorizontalPositiveKernel.lean) · [Aligned rows](ThetaAlignedKernelMass.lean) · [Finite detection and horizontal bounds](ThetaEndpointLargeWave.lean)

## Analytic input and comparison

The prime-size assertion in Lean takes \(\mathtt{TenthPowerOne}\): for every sufficiently large modulus \(m\) some prime \(p\equiv1\bmod m\) satisfies \(p\le m^{10}\). Xylouris's published least-prime exponent implies this input. The proof here does not import a formal proof of Linnik's theorem. The factor \(2^y\) in the modulus gives the lower bound on \(\log p\), while the elementary primorial bound \(n\le4^y\) controls its upper bound. [Prime window](ThetaEndpointPrimeWindow.lean) · [Xylouris](https://doi.org/10.4064/aa150-1-4)

Garaev and Shparlinski use primes in prescribed progressions and many smooth divisors to create discrepancy and large sums of inverse residues. Their Theorem 1.4 gives a fixed-power gain for a shorter range governed by \((\log p\,\log\log p)^{\gamma/(1+\gamma)}\). Their §4 uses a least common multiple of smooth numbers in a dyadic interval. The statement here concerns a subpower gain at \(\log N\) comparable to \(\sqrt{\log p}\), with denominator \(4d\), numerator \(j<\sqrt N\), and the specific congruence class \(p\equiv1\bmod8\). [Garaev–Shparlinski, Theorem 1.4 and §4](https://arxiv.org/pdf/2304.07953) · [DeepMind original sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

Codex assisted with the derivation and Lean formalization.
