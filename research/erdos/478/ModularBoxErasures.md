# Factorial deficits after deleting modular boxes

Fix a rank $r\ge0$. At a prime $p$, consider either open half of the factorial indices, $J=[1,\lfloor p/2\rfloor)$ or $J=(\lfloor p/2\rfloor,p)$. One erasure may delete any set contained modulo $p$ in a box
$$
 \left\{o+\sum_{j=1}^{r} c_j g_j : 0\le c_j\le H(p)\right\}.
$$
The origin and strides belong to $\mathbb F_p$. They can vary with the erasure and with the prime. Dependencies among the strides, wraparound and holes in the box are all allowed. Write $S$ for the remaining indices. [Exact predicate](Erdos478BoxErasureSurvival.lean) · [Modular boxes](Erdos478ModularBoxCoordinates.lean)

If $H(p)^{r(r+1)}\log(p)/p\to0$, there exists a nondecreasing integer function $L(p)\to\infty$ such that a set of ordinary primes of relative natural density one has the following property. In **both** halves, after **any** $L(p)$ or fewer rank-$r$ erasures,
$$
  |\{i!\bmod p:i\in S\}|+L(p)\ \le\ |S|.
$$
The proof chooses $L$ from convergence thresholds and gives no numerical rate for its growth. For two arbitrary strides the span condition is $H(p)^6\log(p)/p\to0$. [Growing erasures and deficit](Erdos478NaturalAffineBoxErasures.lean.in) · [Choice of a single growing budget](Erdos478GrowingAffineBoxBudgets.lean)

There is also a finite-scale statement for fixed deletion count $b$ and deficit $D$. For every $\varepsilon>0$ some $0<\delta\le1$ makes the exceptional fraction below $X$ less than $\varepsilon$ for all sufficiently large $X$. At each good prime the result holds simultaneously for every span $H$ with
$$
 ((r+1)H+1)^{r(r+1)}\le \lfloor\delta p/\log p\rfloor.
$$
For moving spans and fixed $b,D$, the same relative-density-one conclusion holds when the coefficient volume times $\log(p)/p$ tends to zero in relative prime density. [Quantile and density transfer](Erdos478AffineBoxDensity.lean) · [Power comparison](Erdos478AffineBoxSpanPower.lean)

## How much can one box erase?

Take $r+2$ indices in a box. Regard one of their integer coordinate vectors as the base $z$ and denote the other $s=r+1$ vectors by $v_i$. Put $B=(sH+1)^r$. For each $u\in\{0,\ldots,B\}^s$, sum the vectors $u_i v_i+(B-u_i)z$. Every coordinate of the sum lies between 0 and $sBH$. As $(sBH+1)^r<(B+1)^s$, two weight vectors give the same sum. Their difference gives coefficients $a_i$, each of absolute value at most $B$, with at least one nonzero. Applying the modular strides yields $\sum a_i x_i=(\sum a_i)y$, where $y$ is the index at the base. If the sum of the coefficients is zero, the proof truncates at the last nonzero coefficient of the full affine dependence. [Integer pigeonhole argument](Erdos478BoxAffineDependence.lean) · [Modular transfer](Erdos478ModularBoxCoordinates.lean) · [Last coefficient](Erdos478LastAffineCoefficient.lean)

Select even factorial gap lengths from separated bands, along with an actual pair of equal factorial residues in each half. Take alternate bands so that every next degree exceeds the square of the preceding one. Each selected endpoint is a root modulo $p$ of an integral translate of its gap polynomial. Over the rationals the translated polynomial is irreducible. The product of the earlier degrees is smaller than the last degree at every prefix. [Existing band and pair selection](Erdos478ProgressionPairSelection.lean) · [Prefix degrees](Erdos478PrefixDegreeProduct.lean) · [Gap polynomials](Erdos478TranslatedGapPolynomials.lean)

For any choices of the earlier roots, their weighted sum satisfies a monic integral polynomial of degree equal to the product of their degrees. The proof iterates a resultant that adds a weighted root, retaining multiplicities even after a coefficient vanishes. Substituting the nonzero last coefficient times the variable leaves the degree unchanged over the rationals. The resultant with the last, higher-degree irreducible polynomial is therefore a nonzero integer. A modular dependence forces $p$ to divide this integer, even if the last coefficient vanishes modulo $p$. A finite product over bounded gap lengths, endpoints and prefixes handles all such choices. [Multiplicity and exact degrees](Erdos478MultipleRootLabels.lean) · [Iterated sums](Erdos478IteratedEndpointSums.lean) · [Integral obstruction](Erdos478EndpointPatternCertificate.lean) · [Uniform product](Erdos478UniformEndpointPatterns.lean)

There are $(2B+1)^s$ coefficient vectors to cover. Their integer values have polynomial height, so their combined logarithmic prime-divisor weight is bounded by a constant times $(B^s+1)\log(B^s+2)$ for fixed gap cutoff and rank. This is the source of the power $r(r+1)$. Outside the exceptional primes one box can spoil at most $r+1$ selected pairs. This local loss is sharp: any prescribed $r+1$ indices fit in a rank-$r$ box of span one. Taking $D+(r+1)b$ separated pairs leaves at least $D$ disjoint pairs after $b$ erasures. [Coefficient weights](Erdos478AffineBoxPrimeWeight.lean) · [Critical volume](Erdos478CriticalAffineVolume.lean) · [Rank bound](Erdos478BoxCollisionCapacity.lean) · [Surviving pairs](Erdos478BoxErasureSurvival.lean)

## Sources and scope

DeepMind asks whether the factorial image of the **whole** interval $[1,p)$, divided by $p$, tends to $1-1/e$ along all primes. This result proves a growing absolute deficit in the surviving sets on a relative-density-one set of primes. The common monotone budget controls both how many boxes can be deleted and the deficit remaining after deletion. The canonical linear asymptotic remains open. The conditional density-transfer lemmas take a degree-one prime ideal theorem as input. The ordinary-prime specialization discharges it with the pinned, checked development. [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Prime ideal theorem](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/TauCeti/NumberTheory/ArithmeticDirichletSeries/Prime/PrimeIdealTheorem.lean)

Klurman and Munsch give a growing average missing count for the full factorial sequence. Cobeli and Zaharescu study factorial frequencies in the first half. The earlier notebook theorem allows arbitrary subsets of one-stride progressions and gives a square-root coefficient scale. Here a rank-two box can have two unrestricted strides, and the argument handles every fixed finite rank. The live DeepMind, OMA and LTS checks found the host statement and its H1 reduction. The scoped searches returned no matching higher-rank box-erasure declaration. [Klurman–Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Cobeli–Zaharescu](https://arxiv.org/abs/2011.07582) · [Earlier progression erasures](ModularProgressionErasures.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [OMA parent](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/90980) · [LTS target](https://lefttosolve.com/p/Erdos478.erdos_478)

Lean 4.33.1 independently kernel-replayed 331 modules and 489 import edges. The replay rebuilt 18 modules and reused 313 source-, object- and dependency-verified modules, including 197 vendor modules with their qualified proof data. All 18 new objects matched their strict builds byte-for-byte. All 55 new public declarations and five prerequisites used only standard axioms. Ten typed scope checks covered the host limit, exact deletion domains, local capacity, rank-two exponent and jointly growing budget. Only the pinned open host conjecture retained its existing placeholder axiom.

With `notebook` set to the notebook checkout, use the pinned Formal Conjectures Lake environment. Pass `--archive` with the pinned source archive to reuse it.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target affine-box-erasures
```
