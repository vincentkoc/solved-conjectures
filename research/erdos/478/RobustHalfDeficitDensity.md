# Positive lower density for factorial deficits in both halves after erasures

Fix integers $D\ge1$, $b\ge0$ and a real $c>3$. For every sufficiently large $X$, more than a fraction $1/(8(D+b))$ of the primes $p\le X$ have the following property. Put $h=(p-1)/2$ and take either $J=\{1,\ldots,h-1\}$ or $J=\{h+1,\ldots,p-1\}$. Delete up to $b$ arbitrary sets, each of diameter at most $\lfloor p/(\log p)^c\rfloor$. The surviving indices $S$ satisfy
$$
 |S|-|\{j!\bmod p:j\in S\}|\ \ge D.
$$
Both halves and every allowed choice of deletions are covered on the same prime. Write $M_{c,b}(p)$ for the minimum of this deficit over the two halves and all the deletions. Its ordinary prime mean $\pi(X)^{-1}\sum_{p\le X}M_{c,b}(p)$ tends to infinity. [Ordinary prime counts](Erdos478NaturalRobustHalfDeficit.lean.in) · [Minimum and quantifiers](Erdos478WorstSurvivingHalf.lean)

## Counting the surviving pairs

For $1\le r\le n$, consider all collisions $i!\equiv (i+2r)!\pmod p$ with both indices in $[1,p)$. Above the factorial and discriminant cutoffs, their number is the rational root count of the falling-factorial polynomial $x(x-1)\cdots(x-2r+1)-1$. Reflection about $(2r-1)/2$ pairs its roots, with no fixed point in odd characteristic after separable reduction. This works even when the polynomial has fewer than $2r$ rational roots. Wilson reflection pairs the corresponding intervals on the two sides of $h$. Separation allows at most one interval meeting $h$. Its existence would make the total count odd, so exactly half the pairs lie wholly on either side. [Even rational root count](Erdos478EvenGapPartialRootPairs.lean) · [Open-half counts](Erdos478NonsplitHalfCounts.lean)

Choose $3<a<c$. At a density-one set of primes the earlier weighted spacing inequality holds simultaneously for every two collisions. For fixed $K=2n$ and sufficiently large $p$ it separates distinct collisions of lengths at most $K$ by more than $\lfloor p/(\log p)^c\rfloor$ beyond the end of the earlier pair. Indeed, $K^4(\lfloor p/(\log p)^c\rfloor+K+1)\le\lfloor p/(\log p)^a\rfloor$ eventually. Each erasure can therefore destroy at most one of the certified pairs. [Earlier density-one separation](Erdos478JointSpacingDensity.lean) · [Fixed-gap scale](Erdos478FixedGapErasureScale.lean) · [Finite erasure inequality](Erdos478SeparatedHalfMass.lean)

Let $A_n(p)$ be the sum of the half counts and $Q_n=n(n+1)/2$. Each fixed even gap has ordinary mean one over the full domain. Halving its count above the finite cutoff gives $A_n$ mean $n/2$. The bounded variable $V_n(p)=\min(A_n(p),Q_n,M_{c,b}(p)+b)$ still has mean $n/2$. Above the finite cutoffs the only possible loss comes from a density-zero exceptional set, with loss bounded by $Q_n$ after truncation. Since $V_n\le M_{c,b}+b$, taking $n$ arbitrarily large gives divergence of the mean minimum. [Half-count mean](Erdos478HalfMassMean.lean) · [Bounded mean](Erdos478HalfCreditAverage.lean)

For the proportion bound put $q=D+b$ and $n=4q$. Failure gives $V_n\le q-1$, and $V_n\le Q_n=2q(4q+1)$ always. The mean of $V_n$ eventually exceeds $2q-1/2$, so the success fraction exceeds $(q+1/2)/Q_n>1/(8q)$. The degree-one prime ideal theorem is an explicit input in the core theorems. The supplemental module discharges it on the pinned compatible TauCeti sources. [Quantitative proof](Erdos478RobustPrimeHalfDensity.lean) · [Ordinary prime ideal adapter](Erdos478NaturalDensity.lean.in) · [Pinned prime ideal theorem](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/TauCeti/NumberTheory/ArithmeticDirichletSeries/Prime/PrimeIdealTheorem.lean)

At $p=10009$, gap two starts at $2968,7038$ and gap four at $3534,6470$. The quartic has two rational roots. Each half contains one pair at each length. For $c=4$ the permitted diameter is one. It suffices to enumerate adjacent pairs as deletions because any allowed set in the half lies in one such pair, and deleting more indices can only decrease the deficit. Enumeration gives deficits $1038,1061$ in the two full halves, falling to respective minima $1036,1059$ after one erasure. The adjacent pairs $\{1,2\}$ and $\{5005,5006\}$ attain these two minima. The loss of one in the pair certificate can coexist with a larger loss in the total deficit.

Enumeration over all 179 primes from 9500 through 11200 found two quartic roots at 45 primes. The finite separation test held at 179, 179 and 175 primes for largest gaps two, four and six respectively. In all 533 cases the surviving deficit in each half was at least the certified pair count minus one after every adjacent-pair deletion.

## Scope

The earlier half-deficit result gives growing deficits and a common deletion diameter on a quantified sparse set of primes. Here fixed deficits survive erasures of prime-dependent diameter on a positive lower proportion through all large cutoffs. The result gives a lower density and divergence of an ordinary mean. The pinned conjecture asks for the limit of the normalized full factorial image over all primes. [Earlier half-deficit bound](RobustHalfFactorialDeficit.md) · [Full-domain mean literature](https://www.numdam.org/articles/10.5802/jtnb.974/) · [First-half computations of Cobeli and Zaharescu](https://arxiv.org/pdf/2011.07582) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

The live search found the DeepMind statement issue and Open Math Agents reductions for the parent. The Left to Solve solved catalogue contained no entry for Erdős 478 among 24,745 records. None of the returned records stated the two-half erasure bound. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Open Math Agents subgoal](https://github.com/lefttosolve2/open-math-agents/pull/90980) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478)

## Replay

The supplemental replay includes 285 source modules. Lean identified 415 direct dependency edges among them. All 197 external modules match the archive of the pinned port. The core proof uses the notebook’s shared Brun sieve through its earlier finite half-interval construction.

All 285 modules were freshly compiled and independently kernel-replayed, one object at a time. The nine new objects matched the development build byte for byte. The axiom audit checked all 23 new declarations and four earlier inputs. Their axiom sets were contained in `propext`, `Classical.choice` and `Quot.sound`. Eight elaborated examples checked the quantifiers and their relation to the pinned statement. The host declaration still uses `sorryAx`.

From the pinned Formal Conjectures Lake environment, with `notebook` set to the repository's `research` directory, run

```bash
lake build FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean:olean
lake env python3 "$notebook/erdos/478/replay-natural-density" --target robust-half-deficits
```
