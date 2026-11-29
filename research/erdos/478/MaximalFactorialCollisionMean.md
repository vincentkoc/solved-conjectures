# Worst factorial collisions at the two-fifths scale

For a prime \(p\), take the factorials at the \(H+1\) indices \(a,\ldots,a+H\), where \(a\ge1\) and \(a+H<p\). Let \(D_p(a,H)\) count their distinct residues modulo \(p\) and \(E_p(a,H)\) count unordered pairs of indices with equal residues. Define
\[
 S(x)=(x/\log x)^{2/5},\qquad
 M_p(B)=\max_{\substack{1\le H\le B\\1\le a,\ a+H<p}}
             \frac{\max(E_p(a,H)-1,0)}{H},
\]
taking an empty maximum to be zero. A class occupied three times contributes three pairs to \(E\) and two to the image deficit. The maximum includes every placement of every eligible length. [Collision counts](Erdos478WindowCollisionEnergy.lean) · [Maximum](Erdos478WorstCollisionMass.lean)

## Ordinary prime mean and simultaneous windows

For every \(b:\mathbb N\to\mathbb N\) with \(b(p)/S(p)\to0\) along primes, the ordinary prime mean satisfies
\[
 \frac{1}{\pi(X)}\sum_{p\le X,\ p\ {\rm prime}} M_p(b(p)) \longrightarrow 0 .
\]
The summand is uncapped. The hypothesis on \(b\) permits oscillation and imposes no condition on composite inputs. Extending the prime values by zero gives the same averages and the same prime sets. In particular \(b(p)=\lfloor S(p)/L(p)\rfloor\) works for every real profile \(L(n)\to+\infty\), however slowly. [Uncapped mean](Erdos478UncappedCollisionMean.lean) · [Prime-filter hypothesis and arbitrary thinning](Erdos478CanonicalMaximalCollisionMean.lean)

There is a positive nonincreasing \(\tau(p)\to0\) and a single set of ordinary prime density one on which every eligible \(a,H\) with \(H\le b(p)\) satisfies
\[
 E_p(a,H)\le1+\tau(p)H,\qquad D_p(a,H)\ge H(1-\tau(p)).
\]
The worst actual deficit divided by the **number of indices** is therefore at most \((1+H\tau(p))/(H+1)\). This gives image proportion tending to one for all admissible growing spans on the same prime set. The additive one is needed at short spans. At \(p=11,a=2,H=2\), the residues are \(2,6,2\), and the largest relative deficit over starts is exactly \(1/3\). [Density-one statement](Erdos478CriticalCollisionWindows.lean) · [Worst deficit](Erdos478CriticalFactorialWindows.lean) · [Small example](Erdos478CanonicalTwoEndpointWindows.lean)

At a **fixed** critical multiple, put \(C=16+2304/\log 2\). For \(\alpha\ge0,\ 0<e<1,\ \eta>0\), at every sufficiently large \(X\) at least a fraction \(1-(2C\alpha+\eta)/e\) of the primes through \(X\) satisfy both window inequalities with tolerance \(e\) simultaneously for all \(H\le\lfloor\alpha S(p)\rfloor\). For example at least \(3/4\) satisfy \(E\le1+H/4,\ D\ge3H/4\) at every admissible start for \(H\le\lfloor S(p)/200000\rfloor\). This is a lower-density bound. Density one at a fixed positive multiple and the scale \(p^{2/5}\) are open here. [Fixed-scale theorem and numerical specialization](Erdos478CanonicalMaximalCollisionMean.lean)

## Summing endpoint valuations

Use the preceding notebook's positive endpoint certificate \(C(h,r)\). Its prime valuation detects repeated endpoint-grid signatures, and \(\log C(h,r)\le18h^2r^3\log(h+1)\). Fix one integer width \(r\ge1\) across all dyadic spans and put
\[
 V(p,B,r)=\sum_{j=0}^{\lfloor\log_2 B\rfloor}2^{-j}v_p(C(2^{j+1},r)).
\]
The preceding grid count at \(2^j\le H<2^{j+1}\) gives \(M_p(B)\le2/r+B/r^2+V(p,B,r)\). For every finite set of primes \(P\) and \(B\ge1\) one has
\[
 \sum_{p\in P}V(p,B,r)\log p\le144Br^3\log(2B+1).
\]
The factor \(2^{-j}\) comes from division by the actual span. It turns the cost into a geometric sum before the maximum over windows enters the prime average. [Endpoint certificate](Erdos478EndpointValuationBudget.lean) · [Geometric sum](Erdos478GeometricSpanMass.lean) · [Deterministic bound](Erdos478WorstCollisionMass.lean)

For \(\sqrt X\le p\le X\), use the maximum of \(\min(b(p),p)\) on those primes, increased to one if necessary. This handles a nonmonotone cap because \(S(p)\le2S(X)\) on that interval. Choose \(r=\lfloor (X/\log X)^{1/5}/2\rfloor\) and use the elementary Chebyshev lower bound for \(\pi(X)\). For smaller primes the coarse estimate \(M_p(b(p))\le b(p)+1\) suffices. Some constant \(K\) has \(b(p)\le K+\sqrt p\), and \((K+1+X^{1/4})(\sqrt X+1)/\pi(X)\to0\). Passing to a common prime set uses Markov's inequality with a decreasing majorant of the mean. [High-prime envelope](Erdos478MovingSpanEnvelope.lean) · [Small primes](Erdos478SmallPrimeCollisionMass.lean) · [Calibration](Erdos478IntegralMeanCalibration.lean) · [Common tolerance](Erdos478OrdinaryPrimeTolerance.lean)

## Scope and sources

The pinned Erdős 478 asks for the limit \(1-1/e\) of the number of distinct residues on **all** of \(1,\ldots,p-1\), divided by \(p\), along **all primes**. Its positive-index factorial map agrees literally with this one. The result above is partial. The earlier notebook obtained an all-start estimate using \(T^5(\log p)^c\le p,\ c>3\); its vanishing-error range required more logarithmic thinning at exponent \(2/5\). The present result reaches every \(o((p/\log p)^{2/5})\) cap and controls the first moment of the maximum collision count per span after subtracting one collision. The power exponent is the same. [Pinned host declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Previous all-start bound](https://github.com/vincentkoc/solved-conjectures/pull/713) · [Earlier selected Farey windows](https://github.com/vincentkoc/solved-conjectures/pull/560)

Klurman and Munsch study short factorial images using gap polynomials and average the global number of missing residues. The common-root valuation input in the notebook comes from Gómez, Gutiérrez, Ibeas and Sevilla. The live DeepMind, Left to Solve and Open Math Agents checks covered the host issue, formalization and related reductions. Historical priority of this worst-window estimate is unestablished. [Klurman–Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Resultant valuation](https://doi.org/10.1017/S0004972708001275) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Host formalization](https://github.com/google-deepmind/formal-conjectures/pull/5229) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA complement](https://github.com/lefttosolve2/open-math-agents/pull/73610)

## Replay

An independent enumeration checked 174,506 positive windows at 55 primes through 257. Exact integer determinants gave 3,300 prime, cap and width tests of the valuation inequality, including 1,496 with nonzero valuation weight. The maxima for collision excess and image excess differed in 585 of 1,760 prime and span-cap tests.

From the pinned Lean 4.33.1 checkout, with `NOTEBOOK` pointing at this notebook, run

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478CanonicalMaximalCollisionMean
```

The clean Lean 4.33.1 replay rebuilt 130 notebook modules and checked each compiled object by its exact name. All 17 new objects matched the strict development build byte for byte. The 81 new public declarations and four earlier comparison declarations used only `propext`, `Classical.choice` and `Quot.sound`. Seventeen typed checks tested both prime filters, the unrestricted moving cap, the numerical fraction, the exact positive-index factorial map and the short-span obstruction. The canonical host module was rebuilt and replayed separately. Its existing `sorryAx` appears only in the host statement in the comparison audit.
