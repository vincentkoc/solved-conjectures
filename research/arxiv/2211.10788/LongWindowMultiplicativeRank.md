# Multiplicative rank in long windows on the Hosoya diagonals

Let $U_i=F_i+L_{i+1}$ and $V_i=F_i+L_{i-1}$. Take any selection $T$ of their values at physical indices $n+2$ through $n+H+2$, keeping their sites as labels. Put $P=\prod_{u\in T}f(u)$, with $f(u)$ the value at site $u$. Discard exactly the sites for which $f(u)^2\mid P$, and call the remaining set $G$. Then the values in $G$ are multiplicatively independent and
$$
n(|T|-|G|)\le32(H+1)(H+10).
$$
The divisibility test constructs $G$ without factoring the values. For the full two-diagonal window, if $R\ge1$ and $16R(H+10)\le n$, the discarded fraction is at most $1/R$. In particular, the proportion discarded tends to zero in every sequence of windows with $n\to\infty$ and $H=o(n)$. [Core and rank bound](HosoyaLongWindowIndependence.lean) · [Divisibility test](HosoyaWindowDivisorTest.lean) · [Physical index convention](LucasFibonacciToralGaps.lean)

For any finite set $S$ of primes, a subset $G_S\subseteq G$ loses at most a further $|S|$ sites. A product $\prod_{u\in G_S}f(u)^{e_u}$ of signed integer powers is a rational $S$-unit if and only if every $e_u=0$. There is an integer $1\le d\le |G_S|!(n+H+3)^{|G_S|}$ such that for any integer $k$ coprime to $d$, the product is a rational $k$th power times an $S$-unit if and only if $k$ divides every exponent. The conclusions allow $S$ to depend on the window. The question of infinitely many primes equal to an upper value remains open. [Independence modulo rational units](HosoyaLongWindowSUnits.lean) · [Valuation determinant](HosoyaWindowExponentDeterminant.lean) · [Canonical prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Why the loss is quadratic in the width

Write $B_H$ for the product of the nonzero shift determinants of the two diagonals through distance $H$, replacing each zero factor by one. For any anchor site $u$, the product of $\gcd(f(u),f(v))$ over the other sites divides $B_H^2$. Once the anchor is fixed, the direction, distance and pair of diagonals specify the other site. The two copies of $B_H$ account for the two directions. In particular $P$ divides $B_H^2\operatorname{lcm}_{u\in T}f(u)$ in every translate. [Anchor divisibility](HosoyaWindowAnchorProduct.lean) · [LCM and valuation budget](HosoyaWindowDuplicateBudget.lean)

For each prime $p$, anchor at a site where $v_p(f(u))$ is maximal. The sum of its valuations at the other sites is at most $v_p(B_H^2)$. A discarded site has no prime whose valuation there exceeds its total valuation elsewhere. Summing over all discarded sites costs at most twice the budget at each prime. Their product therefore divides $B_H^4$. Using $f(u)^2\ge2^n$ and $B_H\le2^{4(H+1)(H+10)}$ gives the stated count. Each retained site has a dominant prime, and one prime can dominate only one site. Dropping the rows associated with $S$ leaves a strictly diagonally dominant valuation matrix. Its determinant detects rational power relations. [Exceptional product](HosoyaExceptionalValuationMass.lean) · [Shift determinant bounds](LucasFibonacciIsolatedDivisors.lean)

The earlier whole-window theorem keeps *every* site when $4(H+1)(H+10)<n$. The present bound allows wider windows by giving a test for precisely the sites to discard in this construction. It does not assert that the discarded values are dependent. Classical work on least common multiples includes strong divisibility sequences with initial term zero. These two diagonals have different initial values. [Whole-window result](IndependentMovingWindows.md) · [Bousla and Farhi](https://arxiv.org/abs/1907.06700)

## Verification

An independent integer calculation checked both product divisibilities and the exceptional count in 76 windows and subsets. In the full window from counter zero through ten, the test discards 13 of 22 sites. At counters 1,000 through 1,120 it keeps all 242 sites.

Lean 4.33.1 rebuilt 20 proof modules and a separate audit module from frozen sources. All 21 passed independent kernel replay. The 94 axiom reports covered all 20 named declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The live and pinned DeepMind files have the same Git blob, `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The paper-number search found [the formalization issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) and [the source PR](https://github.com/google-deepmind/formal-conjectures/pull/8156). Searches of DeepMind, Open Math Agents and the personal notebook for long-window multiplicative rank, least common multiples and dominant valuations found no corresponding rank-defect statement. Broad Open Math Agents searches for the paper and Hosoya returned no thread. The Left to Solve solved feed had 24,872 DeepMind entries and no match for this source, paper number or Hosoya.

From the notebook root in the pinned environment, run

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaLongWindowSUnits)
~~~

Codex assisted with the formalization.
