# Dyadic Pell bounds for exceptional Jones parameters

Let $m_t=2(2^t+1)/3$ for odd $t\ge3$ and $P_{m,j}=m+X+\cdots+X^j$. An exceptional parameter admits a positive degree $j$ coprime to $\varphi(m_t)$ for which $P_{m_t,j}$ is reducible over $\mathbb Q$. **Through $10^{76}$, only $t=3$ and $t=9$ can be exceptional.** The cubic at three is reducible. The result leaves open whether nine admits a reducible coprime degree. For any two exceptional parameters $t<t'$, the unconditional separation is $2^{(t+1)/2}<t'+3$. The earlier table-free estimate was $2t<t'$. [Parameter theorems](CunninghamJonesDyadicParameterRange.lean) · [Earlier gap, cubic and degree restrictions](ExceptionalJonesParameters.md)

## A lower bound from two modular powers

Reducibility at such a degree gives $3v^2=4^h+11$, where $2h=t+3$. Consider two norm solutions $(2^h,u),(2^l,v)$ with $2\le h<l$. After choosing the sign of $v$, the quotient of the corresponding norm-minus-eleven elements of $\mathbb Z[\sqrt3]$ is integral. Indeed $2^h$ is a unit modulo 11, and the two ratios of coordinates giving square roots of 3 modulo 11 agree up to sign. Write $x_i+y_i\sqrt3=(2+\sqrt3)^i$. Taking absolute values of the quotient coordinates gives a nonzero Pell index satisfying
$$
i<h+l,\qquad 2^h\mid y_i,\qquad
2^l=|2^h x_i\pm 3u y_i|.
$$
For $h\ge3$, $2^h\mid y_i$ forces $2^{h-1}\mid i$. The base case uses $y_i$ modulo 8. The doubling identity $y_{2m}=2x_m y_m$ and coprimality of the two coordinates give the induction. Combining the rank divisibility with $i<h+l$ gives the exponential gap. [Norm quotient](CunninghamJonesNormMinusEleven.lean) · [Index and exact coordinate](CunninghamJonesDyadicPellIndex.lean) · [Dyadic rank](CunninghamJonesDyadicPellRank.lean)

Use $(2^6,37)=(64,37)$ as the base solution. For $l\ge256$, one of $64x_i\pm111y_i$ vanishes modulo $2^{256}$. The kernel checks one zero of each sign by binary powering. Their indices $r_+$ and $r_-$ sum to $2^{255}$, with
$$
r_+=14811609311852526192050678265683761710695718980045719089318628918564402509024 < r_-.
$$
Combining a zero at $i$ with the known zero of the other sign gives $111y_{i+r_\mp}=0$ modulo $2^{256}$ by the Pell addition formula. Since 111 is odd, the rank bound forces $2^{255}\mid i+r_\mp$, hence $r_+\le i<l+6$. Below 256, integer square roots leave only $l=2,3,6$ for $l\ge2$. Thus every exceptional $t$ outside $\{3,9\}$ satisfies the sharper bound $2r_+<t+15$. [Verified binary evaluator](CunninghamJonesModularPellPower.lean) · [Two residues and index floor](CunninghamJonesPellResidueCertificate.lean) · [Norm classification in range](CunninghamJonesDyadicNormRange.lean)

## An alternative to the integral-point table

The unrestricted Lean conclusion takes one explicit analytic hypothesis, `ThreeLogBound`. Let $\alpha=2+\sqrt3$, $a_s=37\sqrt3+s$ for $s\in\{64,-64\}$ and $E=a_s\alpha^i/2^{l+1}-1$. The hypothesis is $\log E>-10^{15}(1+\log(l+6))$ whenever $0<i<l+6$ and $E>0$. Under it the nonnegative integer pairs $(l,v)$ with $3v^2=4^l+11$ are exactly $(0,2),(2,3),(3,5),(6,37)$. This implies $t=3$ or $9$ without an upper cutoff. [Exact hypothesis and classification](CunninghamJonesThreeLogCriterion.lean)

For every norm solution with $l\ge7$, the exact coordinate representation supplies $s,i$ with $0<E<11/2^{2(l+1)}$. To see the sign, the two conjugate contributions $a_s\alpha^i$ and $a_{-s}\alpha^{-i}$ are positive, have product 11, and their difference has absolute value $2^{l+1}$. The second is less than 129, so the first is larger. Taking logs and using $\log x\le2(\sqrt x-1)$ gives $l+6<10^{40}$ under the displayed lower bound. This contradicts $r_+<l+6$ in the remaining modular case. Lean verifies this deduction, including nonvanishing. [Real upper estimate](CunninghamJonesDyadicLinearForm.lean) · [Logarithmic comparison](CunninghamJonesThreeLogCriterion.lean)

On paper the lower bound follows from the real case of Bugeaud, Mignotte and Siksek’s Theorem 9.4, applied to Matveev’s estimate. Use $\mathbb Q(\sqrt3)$ of degree 2, the three positive numbers $2,\alpha,a_s$ and exponents $-(l+1),i,1$. Their maximum absolute exponent is at most $l+6$. Admissible modified heights are $2,2,5$. Indeed $\alpha$ has conjugate $\alpha^{-1}$, and $a_s$ has conjugate $-a_{-s}$. The larger of $a_{64},a_{-64}$ lies between 128 and 129, their product is 11, and the smaller is between $11/129$ and 1. Thus $2h(a_s)=\log a_{64}<5$ and $|\log a_s|<5$. The real-case numerical coefficient is below $2\cdot10^{13}$, so the hypothesis with $10^{15}$ follows. The analytic theorem itself is external to the Lean replay. The published generalized Ramanujan–Nagell table already gives these possible Jones parameters. [Bugeaud–Mignotte–Siksek, Theorem 9.4](https://samirsiksek.github.io/siksek.github.io/papers/fibannalsfinal.pdf#page=16) · [Matveev](https://doi.org/10.1070/IM2000v064n06ABEH000314) · [Earlier table reduction](https://github.com/vincentkoc/solved-conjectures/pull/553)

## Canonical scope and replay

Jones’s polynomial conjecture singles out degree $j=t$ in a prescribed degree range. The unconditional theorem here treats all positive degrees coprime to $\varphi(m_t)$ at the specified parameters. DeepMind’s two declarations concern infinitely many integer prime seeds of each positive exact chain length for $p\mapsto2p\pm1$. Both integer statements and the unrestricted polynomial conjecture remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical Lean source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Lean 4.33.1 independently rebuilt and kernel-replayed 16 proof modules and a separate axiom audit naming all 17 new public theorems. All 68 printed axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures source blobs matched the pin, including the root-level imports. The replay used Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The live DeepMind Cunningham file matched the pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Searches of the DeepMind issues and PRs, Open Math Agents, and 22,727 Left to Solve records found integer-chain work. The earlier personal result supplied the table-conditional classification and the weaker gap. An independent integer calculation checked both 256-bit congruences and enumerated the four norm solutions through exponent 8,192. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set `FC` to the pinned Formal Conjectures checkout and run the focused replay. [Environment and runner](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesThreeLogCriterion)
```

Codex assisted with the formalization.
