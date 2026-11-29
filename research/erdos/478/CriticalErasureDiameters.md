# How wide can an erasure be before factorial collisions disappear?

Fix integers $b,D\ge0$. For a prime $p$ take either open half $J=[1,\lfloor p/2\rfloor)$ or $J=(\lfloor p/2\rfloor,p)$ of the integer indices. Erase the union of at most $b$ finite sets of diameter at most $H(p)$. Write $S$ for the surviving indices. The conclusion at a good prime is
$$
\#\{i!\bmod p:i\in S\}+D\le |S|
$$
for both halves and every allowed erasure. The sets may depend on the prime, the half and the factorials. Their diameter measures distance between indices, so the condition allows holes inside each erased set. [Quantifiers on the indices and erasures](Erdos478MovingErasureSurvival.lean)

- **A positive coefficient at the critical scale.** For every $\varepsilon>0$ some $0<\delta\le1$ works at $H(p)=\lfloor\delta p/\log p\rfloor$. For every sufficiently large $X$, the fraction of primes $p\le X$ failing the simultaneous conclusion is less than $\varepsilon$. The coefficient can depend on $b,D,\varepsilon$.
- **Density one for moving widths.** Suppose that for every $\delta>0$ the primes with $H(p)\log p>\delta p$ have relative natural density zero. Then the good primes have relative natural density one. In particular this holds for every integer width $H(p)=o(p/\log p)$, with no monotonicity requirement. A checked example is $\lfloor p/(\log p\,\log\log p)\rfloor$. For every fixed $c>1$, the ratio of this width before rounding to $p/(\log p)^c$ is $(\log p)^{c-1}/\log\log p$, which tends to infinity. [Unconditional theorems](Erdos478NaturalCriticalErasures.lean.in) · [Moving-width argument](Erdos478SubcriticalErasureDensity.lean) · [Explicit example](Erdos478LogLogErasureWidth.lean)

The earlier two-half density-one theorem treats widths $\lfloor p/(\log p)^c\rfloor$ with $c>3$. Both results give arbitrarily large fixed absolute deficits on density-one sets of primes. The pinned Erdős 478 declaration asks for a specific linear asymptotic for the full image along all primes. Its index interval is $[1,p)$ and its factorial map is exactly $i\mapsto i!\bmod p$. The normalized full-image limit remains open. [Earlier two-half theorem](RobustHalfDensityOne.md) · [Pinned host statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Fixing the sampled gap lengths

For each fixed deficit and target exception fraction, the previous variance estimate supplies a **finite** sample of even gap lengths. Its weighted root count has mean at least $n$ for $n$ sample blocks and squared deviation bounded in prime mean by $24n$. If the sample falls below $L<n$, its squared deviation is at least $(n-L)^2$. This gives an arbitrarily small upper bound on the proportion of primes with sample at most $2(D+b)$, by choosing $n$ first. The resulting gap cutoff $K$ is then fixed throughout the prime limit. [Quantitative lower tail](Erdos478QuantitativeGapSampleTail.lean) · [Variance and source of the mean](Erdos478EvenGapBlockConcentration.lean)

Two collisions of lengths at most $K$ and with lower endpoints at distance at most $M$ force a prime divisor of a positive resultant product. Its logarithm is at most $(M+1)K^4\log(M+K+2)$. For $p$ between $\sqrt X$ and $X$ it suffices to use $M=\lfloor2\delta X/\log X\rfloor+K$. For large $X$ the budget is at most
$$
4K^4\delta X+2(K+1)K^4\log X .
$$
The Chebyshev lower bound for $\pi(X)\log X$ and the negligible contribution of $p<\sqrt X$ now make the exceptional fraction arbitrarily small at fixed $K$, by choosing $\delta>0$ small enough. The choice of $K$ before $\delta$ avoids the two harmonic factors in the earlier estimate uniform over all gap lengths. [Finite certificate](Erdos478PrimeSpacingBudget.lean) · [Counting nearby pairs](Erdos478CriticalErasureClusters.lean) · [Budget](Erdos478CriticalErasureBudget.lean) · [Critical-scale quantile](Erdos478CriticalErasureQuantiles.lean)

Outside the exception, no one erasure can hit two of the certified pairs. Wilson reflection places equal numbers of the even-gap pairs in the two halves. The finite-sample estimate then gives the surviving deficit. Taking the union of the two exceptional events requires no independence. For a moving width, add the exceptional primes where it exceeds the chosen multiple of $p/\log p$ and use monotonicity under smaller erasures. [Survival on a fixed prime](Erdos478MovingErasureSurvival.lean) · [Combining the two prime estimates](Erdos478CriticalErasureTransfer.lean)

## Sources and verification

Klurman and Munsch prove a growing prime-average missing count over the full factorial range. Cobeli and Zaharescu examine first-half factorial frequencies. The contribution here is the simultaneous worst-erasure statement at the stated widths. The ordinary density proof uses the checked degree-one prime ideal theorem from the pinned Tau Ceti port. [Klurman and Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Cobeli and Zaharescu](https://arxiv.org/abs/2011.07582) · [Prime ideal theorem](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/TauCeti/NumberTheory/ArithmeticDirichletSeries/Prime/PrimeIdealTheorem.lean)

The live Left to Solve catalogue listed only the H1 substep for this problem. The Open Math Agents parent and both versions of H1 concern a supplied full-domain missing-count estimate. The notebook and DeepMind searches found no prior result at this erasure scale. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [OMA parent](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Open H1](https://github.com/lefttosolve2/open-math-agents/pull/73610) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/90980) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478)

Lean 4.33.1 kernel-replayed all 306 modules individually. All nine new objects matched a clean independent build byte for byte. Of the earlier modules, 288 had matching source and dependency hashes and were copied from the previous independent build. Nine earlier modules were rebuilt from source during validation of the split objects and their dependents. The replay included the private proof data of all 197 vendor modules. The public replay target resolved the same 306 source files and 448 import edges. All 21 new public declarations and four earlier inputs used only `propext`, `Classical.choice` and `Quot.sound`. Nine typed fixtures checked the pinned host statement, both halves, zero erasures, zero deficit, monotonicity, the critical-width quantifier and the moving-width specializations. The pinned host conjecture carries its existing `sorryAx`.

From the pinned Formal Conjectures Lake environment, set `notebook` to the personal notebook root and run

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target critical-erasure-widths
```
