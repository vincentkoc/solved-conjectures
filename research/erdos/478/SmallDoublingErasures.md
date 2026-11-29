# Factorial deficits after erasing sets with small additive doubling

There is a nondecreasing $L(p)\to\infty$ with the following property on a set of ordinary primes of relative natural density one. In either half of the factorial indices, erase any family of at most $L(p)$ sets. Each erased set may be an arbitrary subset modulo $p$ of a carrier $A\subseteq\mathbb F_p$ satisfying
$$
 |A+A|\le L(p)|A|,\qquad |A|^{L(p)+1}\le p^{L(p)}.
$$
For the surviving indices $S$ one has
$$
 |\{i!\bmod p:i\in S\}|+L(p)\le |S|.
$$
The same prime and the same $L(p)$ work simultaneously for both halves, every family and every qualifying carrier. The halves are $[1,\lfloor p/2\rfloor)$ and $(\lfloor p/2\rfloor,p)$. The size exponent $L(p)/(L(p)+1)$ tends to one. The choice of $L$ is non-effective. [Unconditional theorem with all quantifiers](Erdos478NaturalSmallDoublingErasures.lean.in) · [Growing stages](Erdos478GrowingDoublingBudgets.lean)

For a version with independent fixed parameters, take any integers $K,m,b,D\ge0$. On a set of primes of relative natural density one, $b$ erasures with carrier doubling at most $K$ and carrier size at most $p^{m/(m+1)}$ leave deficit at least $D$ in each half. In particular $m=99$ allows size $p^{99/100}$ at every fixed doubling constant. The small-doubling assumption concerns the carrier. The actual erased subset can have holes and can depend on the selected prime. [Finite predicate](Erdos478SmallDoublingSurvival.lean) · [Fixed-parameter density theorem](Erdos478SublinearDoublingDensity.lean)

## How additive growth forces an endpoint relation

Put $T=A-A$. The Plünnecke–Ruzsa inequality gives $|T|\le K^2|A|$ and $|3A-A|\le K^4|A|$ for nonempty $A$. Ruzsa's covering lemma then supplies a set $F$ of at most $q=K^4$ elements with $A+T\subseteq F+T$. Iteration gives $nA+T\subseteq nF+T$. A sum of $n$ elements of $F$ is determined by the multiplicities of its summands, so
$$
 |nA|\le(n+1)^q K^2|A|.
$$
Both underlying additive inequalities are existing theorems in the pinned mathlib. [Cover and iteration](Erdos478DoublingRemainderCover.lean) · [Multiplicity count](Erdos478BoundedDoublingGrowth.lean) · [Plünnecke–Ruzsa in mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean) · [Ruzsa covering in mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/RuzsaCovering.lean) · [Petridis](https://arxiv.org/abs/1101.3507)

Set $s=(m+1)(q+1)$ and $B=\lceil p^{1/(s+1)}\rceil$. If a carrier contains $s+1$ selected endpoints $x_1,\ldots,x_s,z$, send each weight vector $u\in\{0,\ldots,B\}^s$ to
$$
 \sum_{i=1}^s \bigl(u_i x_i+(B-u_i)z\bigr)\in(sB)A.
$$
For sufficiently large $p$, the growth bound on $(sB)A$ is strictly smaller than $(B+1)^s$. The inequality uses $|A|^{m+1}\le p^m$, $p\le B^{s+1}$ and the identity $(s-q)(m+1)=(s+1)m+1$. Two weight vectors therefore coincide in value. Their difference gives a nonzero affine relation with each coefficient bounded in absolute value by $B$. The obstruction volume satisfies $B^s\log(p)/p\to0$. Increasing $s$ with the **fixed** parameters $m,K$ is what permits size exponents arbitrarily close to one. [Grid inequality](Erdos478SublinearCarrierGrid.lean) · [Affine relation](Erdos478SumsetEndpointRelation.lean) · [Coefficient height](Erdos478SublinearCoefficientHeight.lean)

Select collision pairs with gap lengths in separated bands. The earlier integral resultant excludes the affine relation outside a small exceptional set of primes, uniformly over the choices of endpoints. Each carrier can thus hit at most $s$ selected pairs. Starting with $D+sb$ pairs gives the fixed-parameter deficit. The pinned degree-one prime ideal theorem supplies the ordinary-prime average. Diagonalizing the nested fixed-parameter statements gives the common growing stage. [Collision capacity](Erdos478SmallDoublingCollisionCapacity.lean) · [Band selection](Erdos478SeparatedCarrierWitnesses.lean) · [Earlier resultant](Erdos478AffineCollisionRootObstruction.lean) · [Verified prime ideal theorem input](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/TauCeti/NumberTheory/ArithmeticDirichletSeries/Prime/PrimeIdealTheorem.lean)

## The obstruction at linear size

If $1\le H\le p$ and $bH\ge\lfloor p/2\rfloor-1$, then $b$ or fewer intervals of length $H$ can erase the entire first half. Each has a modular carrier of exactly $H$ elements and doubling at most two. Thus any positive fixed fraction of $p$ as the allowed carrier size fails once enough deletions are available. More precisely, on every prime satisfying the growing-stage conclusion with $L=L(p)\ge2$, one necessarily has
$$
 L^{L+1}<p.
$$
Indeed, if $p\le L^{L+1}$, the interval length $\lfloor p/L\rfloor$ qualifies and $L$ such intervals suffice. This gives an upper ceiling on a successful stage. The proof supplies no lower growth rate. [Interval carriers](Erdos478ModularIntervalCarriers.lean) · [Exact covering obstruction and stage ceiling](Erdos478LinearCarrierObstruction.lean)

## Sources and scope

DeepMind's conjecture asks whether the whole factorial image divided by $p$ tends to $1-1/e$ along all primes. Here the conclusion is an absolute collision deficit after deletions, on ordinary primes of relative natural density one. Klurman and Munsch studied the mean missing count for the whole interval. Cobeli and Zaharescu studied factorial frequencies in the first half. The previous notebook result handles boxes of prescribed rank and span. No coordinates or strides are required of the carriers here. The scoped DeepMind, OMA, LTS and notebook comparisons found the host problem, its H1 reduction and the earlier box result. [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Klurman and Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Cobeli and Zaharescu](https://arxiv.org/abs/2011.07582) · [Previous box theorem](ModularBoxErasures.md) · [OMA parent](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/90980) · [LTS](https://lefttosolve.com/p/Erdos478.erdos_478)

Lean 4.33.1 independently kernel-replayed 343 modules and 505 import edges. The replay rebuilt 15 modules and reused 328 source-, object- and dependency-verified modules, including 197 vendor modules with their qualified proof data. All 15 new objects matched their strict builds byte-for-byte. All 36 new public declarations and seven prerequisites used only standard axioms. Ten typed scope checks covered the host limit, both half-intervals, arbitrary subsets of the carriers, polynomial sumset growth, fixed 99/100 exponent, growing budget, interval obstruction and stage ceiling. Only the pinned open host conjecture retained its existing placeholder axiom.

With `notebook` set to the notebook checkout, run the following command from the pinned Formal Conjectures Lake environment. Pass `--archive` with the pinned source archive to reuse it.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target small-doubling-erasures
```
