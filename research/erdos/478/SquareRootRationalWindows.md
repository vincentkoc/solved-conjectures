# Factorial collisions in rational windows at the square-root scale

Let \(p\) be prime, \(a\ge1\), \(H\ge0\) and \(a+H<p\). Count all unordered pairs of equal residues in \((a+i)!\bmod p\), \(0\le i\le H\), and call the count \(E_p(a,H)\). Given nonnegative integer budgets \(T,Q\), admit the window if some integers \(1\le b\le Q\) and \(m\) satisfy
\[
 bH\le T,\qquad mp-2T\le ba,\qquad b(a+H)\le mp+2T.
\]
There is no coprimality hypothesis. This condition permits shifted starts on either side of \(mp/b\). For each prime take the largest \(E_p(a,H)/H\) over all admitted positive spans, using zero when the family is empty. [Exact grid criterion](Erdos478RationalGridWindows.lean) · [Maximum over actual windows](Erdos478WorstAnchoredEnergy.lean)

For arbitrary integer-valued profiles \(T(p)\ge0\), the ordinary prime mean of this maximum tends to zero in each row. The little-oh conditions are imposed only along primes.

| Denominators | Height budget |
| --- | --- |
| Any fixed cap \(Q=q\) | \(T=o(\sqrt{p/\log p})\) |
| All \(b\) with \(bH\le T\) | \(T=o(\sqrt p/\log p)\) |
| \(\log Q(p)\le A(\log p)^c\) eventually, \(Q\ge1\), fixed \(A\ge0,\ 0\le c\le1\) | \(T=o(\sqrt{p/(\log p)^{1+c}})\) |

For each profile there is a positive nonincreasing \(\tau(p)\to0\) and a set of primes of ordinary relative density one on which **every admitted window simultaneously** satisfies
\[
 E_p(a,H)\le\tau(p)H,\qquad
 \frac{H+1-D_p(a,H)}{H+1}\le\frac{\tau(p)H}{H+1}.
\]
Here \(D_p(a,H)\) counts distinct residues among the \(H+1\) entries. The same bound holds after maximizing the deficit over all admitted starts at any fixed span, including an empty set of starts. Whenever \(\tau(p)H<1\) the factorial map is injective on that window. For \(b=1\) the law applies to **every** valid window of span \(H\le T\) contained in the first \(2T\) positive indices or starting at \(a\ge p-2T\). [Ordinary means](Erdos478SquareRootAnchorMeans.lean) · [Interpolating denominators](Erdos478InterpolatedAnchorWindows.lean) · [Density and exact injectivity](Erdos478DensityOneAnchorImages.lean) · [Worst relative deficit and both ends](Erdos478CanonicalSquareRootWindows.lean)

## Counting a pair by its actual gap

For a collision at offsets \(i<j\), put \(k=j-i\) and \(x=b(a+i)-mp\). Consecutive positive factorials cannot agree before \(p\), so \(k\ge2\). The integer
\[
 F_k(x,b)=\prod_{r=1}^k(x+rb)-b^k
\]
is nonzero and divisible by \(p\). Give \((b,k,x)\) weight \(v_p(|F_k(x,b)|)/k\). A fixed lift of a single window maps its colliding pairs injectively to \((k,x)\), since \(b>0\). Each pair contributes at least \(1/H\). All the keys satisfy \(2\le k\le T/b\) and \(|x|\le2T\). This charges the entire pair count, including the first collision. [Nonzero homogeneous form](Erdos478RationalStartNorm.lean) · [Window injection](Erdos478AnchoredPairInjection.lean)

Sum these weights over \(1\le b\le\min(T,Q)\), admissible \(k\), and \(-2T\le x\le2T\). Write the sum as \(M(p,T,Q)\). For every finite set \(P\) of primes and \(T,Q\ge1\),
\[
 \sum_{p\in P}M(p,T,Q)\log p
 \le T(4T+1)\log(6(T+1))\bigl(1+\log\min(T,Q)\bigr).
\]
The factorization sum for each integer costs at most its logarithm. Since \(|F_k|\le (6(T+1))^k\), the division by \(k\) cancels the degree. There are \(4T+1\) numerators and at most \(T/b\) gaps per denominator. Summing \(1/b\) gives the last factor. The Lean statement includes zero budgets. [Single-gap bound](Erdos478ReciprocalGapValuation.lean) · [Harmonic sum](Erdos478HyperbolicAnchorBudget.lean)

In the ordinary mean over \(p\le X\), use the finite mass estimate for \(p\ge\sqrt X\). There \(\log p\ge(\log X)/2\). For smaller primes, the largest energy per step is at most \((T(p)+1)/2\). The small-prime contribution tends to zero by the elementary lower bound on \(\pi(X)\). A maximum over the large primes handles nonmonotone budgets. In the interpolation row the effective cost is proportional to the square of \(T/\sqrt{p/(\log p)^{1+c}}\). [Finite mean](Erdos478AnchoredPrimeMean.lean) · [Prime envelope](Erdos478PrimeBudgetEnvelope.lean) · [Cost calibration](Erdos478AnchorCostCalibration.lean) · [Weighted mean](Erdos478WeightedAnchorMean.lean)

## Comparison and replay

The pinned question asks for \(|A_p|/p\to1-e^{-1}\) for \(A_p=\{n!\bmod p:1\le n<p\}\) along the prime filter. Here the map, positive indices and prime filter for the height profiles agree with the host. The window conclusion concerns the maximum on a restricted family and uses ordinary counting density over primes. The global limit remains open. Klurman and Munsch bound interval images at each prime and study mean omissions in the global image. Grebennikov, Sagdeev, Semchankau and Vasilevskii give a lower bound in longer intervals at each prime. [Pinned Erdős 478](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Klurman–Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Grebennikov et al.](https://doi.org/10.4171/rmi/1422)

Earlier notebook results give exact injectivity under a cubic height condition, a two-fifths-scale law at arbitrary starts with a one-collision allowance, and joint image bounds on a union of two endpoint intervals. The present estimate measures the full pair count inside each individual shifted rational window. Estimates for a uniformly chosen start use a different average. [Rational height](RationalFactorialStarts.md) · [Arbitrary starts](MaximalFactorialCollisionMean.md) · [Two-ended joint image](TwoEndedFactorialImages.md) · [Start average](TypicalFactorialWindows.md) · [Intersections across rational windows](CompleteRationalWindowImages.md)

The live DeepMind issue and PR concern the host statement. Open Math Agents has a complement-counting and prime-filter reduction. Its H1 contribution converts the image to \(\mathbb Z/p\mathbb Z\). The checked Left to Solve index had no parent or child entry for this target. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [DeepMind PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA H1](https://github.com/lefttosolve2/open-math-agents/pull/90980) · [Left to Solve](https://www.lefttosolve.com/api/solved)

An independent exact-arithmetic enumeration used all 37 primes through 157 and 32 height/denominator cutoff pairs. Among 433,340 window-and-cutoff cases, 148,882 admitted a lift. All 44,475 collision witnesses across 272,937 lifts satisfied the valuation bound. The checks included 4,956 admitted windows ending at \(p-1\). For example \(p=11,\ a=2,\ H=6,\ T=7,\ Q=1\) gives four equal pairs and a deficit of three. At \(p=31,\ T=4\) the interior window \([17,19]\) has values \(24,29,24\). Its lift uses \(b=2,m=1\). No denominator-one lift fits the box.

Lean 4.33.1 rebuilt 131 notebook modules from source and replayed all 131 compiled objects by their exact module names. All 14 new objects matched the strict development build byte for byte. The independent axiom audit covered 51 new and five earlier declarations. It found only `propext`, `Classical.choice` and `Quot.sound`. Twenty typed checks compared the pinned positive factorial map, prime filter, prime mean, quantifiers, zero budgets, both endpoint strips and an interior denominator-two collision. A separate rebuild and exact-name kernel replay checked the pinned host declaration with its existing placeholder isolated.

Run the focused replay from the pinned Lean checkout, with the notebook path in `NOTEBOOK`.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478CanonicalSquareRootWindows
```
