# Jones polynomials in prime-power degrees at their own parameter

Let $P_{m,j}(X)=m+X+\cdots+X^j$. Suppose $t\ge11$ is prime and 2 has order $t(t-1)$ modulo $t^2$. Set $m=2(2^t+1)/3$. For **every** $a\ge0$, $P_{m,t^a}$ is reducible over $\mathbb Q$ exactly when $a=1$. For example, $t=29$ gives $m=357913942$, with odd part $59\cdot3033169$ and $59^2\nmid m$. The order hypothesis is checked directly for this example. The general theorem places no condition on the prime factors of the odd part of $m$. [Tower theorem and example](CunninghamJonesPrimeIndexTower.lean)

In Conjecture 4.1, Jones takes $t=2\lceil(k+1)/2\rceil+1$ and predicts the classification in every degree $j\ge t-k$. The theorem here covers the indicated powers of eligible $t$. The pinned DeepMind declarations ask for infinitely many integer prime seeds of each exact chain length, for each sign. Those questions, the unrestricted polynomial degree classification and the infinitude of eligible $t$ remain open here. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer predicates and declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## A small factor from reduction modulo two

In a monic integral factorization $AB=P_{m,j}$, reduction at a prime $p\mid m$ leaves $X(1+X+\cdots+X^{j-1})$. For $j>1$ coprime to $p$, any irreducible factor of $\Phi_j$ over $\mathbb F_p$ has degree $\operatorname{ord}_j(p)$. It divides one of the reduced factors, so the other has degree at most $j-\operatorname{ord}_j(p)$. Lifting the order at $t^2$ by the odd-prime lifting-the-exponent formula gives order $(t-1)t^{a-1}$ at every $t^a$ with $a\ge2$. Put $b=t^{a-1}$. One integral factor then has degree $e\le b$. [Frobenius degree bound](CunninghamJonesLongFrobeniusOrbit.lean) · [Prime-power order lift](CunninghamJonesDyadicOrderLift.lean) · [Mathlib finite-field factorization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Cyclotomic/Factorization.lean)

## An integral resultant bounds the factor constant

Use the integer polynomial $Q(X)=\prod_{h=1}^{12}(1+X+\cdots+X^{h-1})$. The coefficient absolute values of $(1-X)^{12}Q(X)=\prod_{h=1}^{12}(1-X^h)$ sum to 72. A checked integer coefficient recurrence proves this identity and bound. At a Jones root $z$ we have $|z|>1$ and $z^{j+1}=m-(m-1)z$. Expanding the squared norms gives either $|z^{j+1}|\le m|1-z|$ or $|z^{j+1}|^2\le m|z|^2$. In the second case use $|Q(z)|\le12!\,|z|^{66}$ and $12!\le72m^6$ for $m\ge14$. Both cases give
$$
 |z|^{12(j+1)}|Q(z)|\le 72m^{12}|z|^{79}.
$$
For a monic integral factor $A$, the product of the $Q(z)$ over its roots is the integer resultant. It is nonzero since the zeros of $Q$ lie on the unit circle. Multiplying the root bounds gives $c^{12(j+1)}\le (72m^{12})^e c^{79}$, where $c=|A(0)|$. [Coefficient certificate](CunninghamJonesAuxiliaryCertificate.lean) · [Norm dichotomy](CunninghamJonesAffineDichotomy.lean) · [Root inequality](CunninghamJonesWeightedRoot.lean) · [Resultant and factor bound](CunninghamJonesAuxiliaryResultant.lean)

If both factors have positive degree, the smaller one has $c\ge2$. For $t\ge11$, the inequality $8\cdot72m^{12}\le5\cdot2^{12t}$, together with $j=tb$ and $e\le b$, forces $c=2$ and $8^b\le2^{67}5^b$. Hence $b<100$. For $a\ge3$ we would have $b\ge121$. At $a=2$, the earlier constant-two congruence forces $t^2\equiv t\pmod{t(t+1)}$, impossible modulo $t+1$. At $a=0$ the polynomial is linear, and at $a=1$ its root $-2$ gives the prescribed factor. [Integer estimates](CunninghamJonesTowerMargin.lean) · [Constant-two congruence](JonesComplementaryOrders.md) · [Rational roots](CunninghamJonesLinearFactors.lean)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed 14 proof modules and a separate audit of all 13 new public theorems. The 53 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The 282 recursively resolved Formal Conjectures source blobs, including umbrella files, matched `f606af160664c5a10952e9a957b100a1cd45bbeb` against Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

An independent modular calculation checked all twelve eligible primes from 11 through 120 at exponents two and three, the bound on $m$, and the integer coefficient sum. The live DeepMind source matched the pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. A search of open and closed DeepMind and Open Math Agents work, the personal notebook, and 22,945 Left to Solve records located the integer statement, its three indexed reductions, and earlier polynomial results on ternary degrees, complementary factor orders and trace bounds. Those results use different parameter or degree restrictions. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Related PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Ternary degree result](https://github.com/vincentkoc/solved-conjectures/pull/312) · [Factor degrees](https://github.com/vincentkoc/solved-conjectures/pull/305) · [Trace bound](https://github.com/vincentkoc/solved-conjectures/pull/706) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set `FC` to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesPrimeIndexTower)
```

Codex assisted with the formalization.
