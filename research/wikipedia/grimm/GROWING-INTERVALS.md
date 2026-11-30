# Distinct prime divisors on growing intervals

Set $H_X=\sqrt{\log X\,\log\log X}$. For every $c,b>0$ with $c(c+b)<1/2$, all sufficiently large integers $X$, and every integer $2\le k\le\exp(cH_X)$,
$$
\frac1X\#\{1\le n\le X:\ n,n+1,\ldots,n+k-1\ \text{have no system of distinct prime divisors}\}
\le 2e^{-bH_X}.
$$
A system assigns a different prime to each entry, with each assigned prime dividing that entry. The estimate applies even when the interval contains primes.

For every $0<c<1/\sqrt2$, the proportion of starts admitting a system for **every** $k\le\lfloor\exp(cH_X)\rfloor$ tends to one. Restricting a system for the longest interval supplies a system for every shorter one. The pinned conjecture requires a system at every start and length satisfying its compositeness hypothesis. The exception bound permits individual failures. [Pinned Grimm declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Grimm.lean#L32-L41)

## Counting exceptional starts

Write $\Psi(Z,k)$ for the count of positive integers at most $Z$ whose prime factors are all strictly less than $k$. If none of the $k$ entries is $k$-smooth, pick a prime $p\ge k$ from each entry. Two entries cannot share a chosen prime, since their positive difference is smaller than $k$. Every exceptional start is therefore a smooth integer minus an offset in $\{0,\ldots,k-1\}$, giving the finite bound $k\,\Psi(X+k,k)$.

Rankin’s method bounds $\Psi(Z,k)$ by $Z^s\prod_{p<k}(1-p^{-s})^{-1}$ for $s>0$. The Lean proof uses mathlib’s finite Euler product over smooth numbers. At $s=1+1/\log k$, comparison with the integral of $t^{-s}$ gives $\sum_{p<k}1/p\le e\log(1+\log k)$. For $s=1-d$ and $0\le d\le1/2$, each $u=p^{-s}$ is at most $3/4$, so $\log(1-u)^{-1}\le4u$. Together these bounds give, for $2\le k\le X$,
$$
\frac{\#\mathrm{failures}}X
\le 2\exp\!\left(\log k-d\log X+
  4\exp(1+d\log k)\log(1+\log k)\right).
$$
Choose $c(c+b)<a<1/2$ and $d=a\log\log X/(cH_X)$. The prime-product contribution is $O((\log X)^a\log\log X)=o(H_X)$ and $d\log X=(a/c)H_X$. This yields the claimed exponential saving. [Rankin’s method in Granville’s account](https://dms.umontreal.ca/`andrew/PDF/Smooth1.pdf)

## Relation to earlier work

Laishram and Murty study the maximum length $g(n)$ with a prime representation, using intervals starting at $n+1$. Their Theorem 1(ii) bounds the number of $n\le X$ with $g(n)\ge n^\varepsilon$. They also recall the Ramachandra–Shorey–Tijdeman lower bound $g(n)\gg(\log n/\log\log n)^3$ at **every** sufficiently large start. The present estimate gives a larger lower scale at **almost every** start, through an elementary smooth-number upper bound. It makes no mathematical priority claim. [Laishram and Murty](https://arxiv.org/abs/1306.0765)

The desk’s short-run proofs and Hall-type reductions describe individual deficient sets of offsets, including obstructions involving smooth entries and divisibility by least common multiples of distances. The result above bounds the number of exceptional starts uniformly in a growing length. [Short-run reduction](https://github.com/lefttosolve2/open-math-agents/pull/8888) · [Smooth Hall subsets](https://github.com/lefttosolve2/open-math-agents/pull/19469) · [Distance reduction](https://github.com/lefttosolve2/open-math-agents/pull/140572)

## Lean replay

In the namespace `Grimm.SmoothIntervals`, `growing_exception_bound` is the finite exceptional fraction and `original_density_one` is the simultaneous limit. The declaration `original_type` checks the literal type of `Grimm.grimm_conjecture` against the prime representation used here.

Independent elaboration and kernel replay on Lean 4.33.1 checked eight module objects and 12 named reports at the pinned revision. Their axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`.

With `runner` the absolute path to this notebook’s `scripts/replay-research`, run the following in the pinned Formal Conjectures checkout.

```sh
lake env python3 "$runner" GrimmGrowingRepresentations
```
