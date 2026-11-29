# Factorial deficits after erasing modular arithmetic progressions

Fix integers $b,D\ge0$. At a prime $p$, choose either half of the factorial indices,
$$
J=[1,\lfloor p/2\rfloor)\quad\text{or}\quad J=(\lfloor p/2\rfloor,p).
$$
Delete any $b$ or fewer sets of indices. Modulo $p$, each deleted set must lie in some progression $\{a+jd:0\le j\le H(p)\}$, with the offset and stride in $\mathbb F_p$. Each set may have holes, wrap around zero and use its own stride. All choices may depend on the prime, the half and the factorial values. If $S$ denotes the indices that remain, the assertion at a good prime is
$$
\#\{i!\bmod p:i\in S\}+D\ \le\ |S|
$$
simultaneously for both halves and all permitted deletions. [Finite predicate](Erdos478ProgressionErasureSurvival.lean) · [Unconditional ordinary-prime theorems](Erdos478NaturalProgressionErasures.lean.in)

For every integer span $H(p)$ with $H(p)^2\log p/p\to0$, good primes have relative natural density one. The proof also allows this ratio to tend to zero in relative prime density. For every $\varepsilon>0$, some $0<\delta\le1$ makes the fraction of bad primes below $X$ less than $\varepsilon$ for every sufficiently large $X$ at the span
$$
H(p)=\left\lfloor\sqrt{\left\lfloor\delta p/\log p\right\rfloor}\right\rfloor.
$$
Here $\delta$ may depend on $b,D,\varepsilon$. The earlier ordinary-diameter theorem reaches $o(p/\log p)$ for deletions measured by integer distance. An arbitrary modular stride can send two adjacent progression positions to opposite ends of a half. [Critical coefficient and moving spans](Erdos478ProgressionErasureDensity.lean) · [Earlier integer-diameter theorem](CriticalErasureDiameters.md)

## Why one progression can destroy only two selected pairs

1. Choose $D+2b$ separated bands of even factorial gaps. Each band starts at or above the square of the preceding band's upper endpoint. The even-gap root-count estimate supplies a finite upper endpoint such that each band contains a collision pair with arbitrarily high prime probability. A finite union bound makes all the bands available together. Wilson reflection gives one pair of each selected gap length in each open half, and the bounded-gap separation theorem makes their endpoints disjoint for all sufficiently large primes. [Selecting the bands](Erdos478FrequentSeparatedBands.lean) · [Selecting the pairs](Erdos478ProgressionPairSelection.lean) · [Reflection counts](Erdos478NonsplitHalfCounts.lean)
2. Suppose a modular progression meets endpoints $x,y,z$ of three selected pairs at positions $i,j,\ell$. Set $a=j-\ell$ and $b'=\ell-i$. Then $ax+b'y=(a+b')z$ in $\mathbb F_p$, with $|a|,|b'|\le H$ and $a+b'\ne0$ in $\mathbb Z$. The last inequality uses $x\ne y$ modulo $p$. The stride has disappeared. [Endpoint relation](Erdos478AffineProgressionEndpoints.lean)
3. Each chosen endpoint is a root of an integral translate of the factorial gap polynomial. For gap lengths $r,s,t$ in increasing bands, $rs<t$. Over $\mathbb Q$, the sums $a\alpha+b'\beta$ of roots of the first two polynomials satisfy a monic polynomial of degree $rs$. Substituting $(a+b')X$ preserves that degree. The third polynomial is irreducible of degree $t$, so its resultant with the substituted polynomial is nonzero. The modular endpoint relation forces $p$ to divide this integer. A finite product covers both choices of endpoint for every permitted triple of gap lengths. [Exact degrees](Erdos478SeparatedAffineDegrees.lean) · [Integral certificate](Erdos478ModularProgressionCertificate.lean) · [All endpoint choices](Erdos478BoundedProgressionTriples.lean)
4. The certificate is a fixed integral polynomial in two coefficients. Its growth is polynomial throughout the coefficient box. Multiplying the nonzero specializations over $|a|,|b'|\le H$ gives a bound of order $(1+H^2)\log(2+H)$ for the sum of logarithms of exceptional primes, with a constant depending on the fixed bands. Comparing with the prime count gives the positive coefficient $\delta$ above. Outside these exceptions each deletion hits at most two selected pairs. Any two prescribed indices fit into a progression of span one, so the local loss of two is attainable. At least $D$ disjoint equal-value pairs survive, each costing one distinct factorial value. [Coefficient budget](Erdos478AffineCoefficientBudget.lean) · [Exception count](Erdos478ProgressionObstructionDensity.lean) · [Erasure count](Erdos478ProgressionErasureSurvival.lean)

## Relation to Erdős 478

The host asks whether the size of the factorial image on the entire interval $[1,p)$, divided by $p$, tends to $1-1/e$ along all primes. The result here uses the same map $i\mapsto i!\bmod p$ and proves an absolute deficit on a relative-density-one set, uniformly over two halves and all admissible erasures. The host's linear asymptotic remains open. Klurman and Munsch prove a growing average missing count on the full interval. Cobeli and Zaharescu study factorial frequencies in the first half. The ordinary-prime specialization uses the pinned, checked degree-one prime ideal theorem. [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Klurman and Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Cobeli and Zaharescu](https://arxiv.org/abs/2011.07582) · [Prime ideal theorem](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/TauCeti/NumberTheory/ArithmeticDirichletSeries/Prime/PrimeIdealTheorem.lean)

The live DeepMind, Left to Solve and Open Math Agents checks identified the canonical factorial problem and the H1 missing-count reduction. The solved catalogue had 25,509 entries and one matching substep, H1. The related notebook result on progressions bounds the size of the image inside arithmetic classes. The present theorem bounds the deficit of the image after deleting progressions of arbitrary modular stride. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478) · [OMA parent](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Open H1](https://github.com/lefttosolve2/open-math-agents/pull/73610) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/90980) · [Arithmetic-class images](Erdos478CanonicalProgressionImages.lean.in)

Lean 4.33.1 independently kernel-replayed 317 modules connected by 470 import edges. All 13 new modules were rebuilt from source and produced byte-identical objects. Across the closure, 304 modules reused independently qualified objects with matching source, dependency and object hashes, and 13 were rebuilt. The 197 vendor modules included their private proof data. The 66 new public declarations and five imported inputs use only standard axioms. Eight typed fixtures checked the canonical conjecture, domain, critical coefficient, arbitrary strides, sharp local loss and moving-span conclusions. Only the open host statement carried its existing `sorryAx`.

From the pinned Formal Conjectures Lake environment, run

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target modular-progression-erasures
```
