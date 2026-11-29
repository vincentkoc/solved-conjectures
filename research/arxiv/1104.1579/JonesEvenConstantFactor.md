# The even-constant irreducible factor in Jones's polynomial family

For odd $t\ge3$, put $m_t=2(2^t+1)/3$ and $P_{t,j}=m_t+X+\cdots+X^j$. At every $j>0$ there is **exactly one** monic irreducible factor over $\mathbb Z$ with even constant term. It remains irreducible over $\mathbb Q$. At $j=t$ this factor is $X+2$. At every $j>t$ its degree $d$ satisfies $2d>t+1$. No assumption on the factorization of $m_t/2$ is needed. [Existence, uniqueness and degree](CunninghamJonesMacroscopicFactor.lean)

There is a bound on both sides of the diagonal. Take any positive $j\ne t$ and any nonconstant monic divisor $A\in\mathbb Z[X]$ of $P_{t,j}$ with even constant. Its value at $-2$ has exact 2-adic valuation $\min(t,j)+1$. For every integer $k$ with $kj>t$, its degree satisfies
$$
(k+1)\deg A>\min(t,j)+1.
$$
In particular one may take $k=\lfloor t/j\rfloor+1$ throughout. At $j>t$ take $k=1$. The bound proves that a particular irreducible factor grows even at composite odd parts. It leaves open whether the complementary factor has positive degree off the diagonal. [Exact power of two](CunninghamJonesExactDyadicValue.lean) · [Degree for arbitrary monic divisors](CunninghamJonesDyadicEvaluation.lean)

## Proof

Evaluating the geometric-sum identity at $-2$ gives $3P_{t,j}(-2)=2^{t+1}-(-2)^{j+1}$. Off the diagonal the two powers have different valuations. Since $m_t\equiv2\bmod4$, any factorization with an even constant on one side has an odd constant on the other. Evaluation at $-2$ preserves that parity. The odd cofactor therefore carries none of the powers of two in $P_{t,j}(-2)$. A monic even-constant divisor of least degree must be irreducible, and primality in $\mathbb Z[X]$ proves its uniqueness. [Signed evaluation](CunninghamJonesDyadicEvaluation.lean) · [Irreducible divisor](CunninghamJonesMacroscopicFactor.lean)

If $z$ is a complex root, then $|z|>1$ and $z^{j+1}=m_t-(m_t-1)z$, so $|z|^j\le2m_t<2^{t+1}$. For $kj>t$ this gives $|z|<2^k$. Multiplying $|-2-z|<2^{k+1}$ over the roots of $A$ gives the strict upper bound $|A(-2)|<2^{(k+1)\deg A}$. The exact power of two gives the opposite lower bound. [Radius and root product](CunninghamJonesDyadicRadius.lean) · [Root separation](CunninghamJonesFactorAtOne.lean)

## Scope and verification

Jones's Conjecture 4.1 concerns full irreducibility at the nonexceptional degrees in the paper's range. The canonical DeepMind declarations quantify over positive lengths of exact first- and second-kind chains of natural primes. Both infinitude questions remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer-chain predicates and hypotheses](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

As a separate check, integer polynomial factorization tested 366 parameter-degree pairs. The test used every odd $t$ from 3 through 31 and all $j$ in $\{1,\ldots,13\}\cup[\max(1,t-8),t+9]$. Each factorization multiplied back to the original polynomial. The unique even-constant factor occurred with multiplicity one in every pair. The exact valuation and degree inequality held in all 351 off-diagonal cases, including 136 above the diagonal. Every one of the 15 diagonal cases gave $X+2$.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 10 proof modules and a separate named-audit module from frozen sources. All 11 modules passed independent kernel replay. The 53 axiom reports covered all 15 new theorems and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures source files, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The pinned and live DeepMind declarations shared blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Searches of open and closed DeepMind and Open Math Agents issues and pull requests found the integer statement work and no matching even-constant factor result. The three Cunningham entries among 24,363 Left to Solve records concern integer prime seeds. [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesExactDyadicValue CunninghamJonesMacroscopicFactor)
~~~

Codex assisted with the formalization.
