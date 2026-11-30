# Prime-or-semiprime Cunningham successors above level four sevenths

Assume that for some real $\theta>4/7$ and $C>0$, every natural $x>2$ satisfies
\[
\sum_{1\le d\le x^\theta}E(x,d)\le Cx/(\log x)^3,
\]
where $E$ is the pinned Elliott–Halberstam prime-counting discrepancy. There is a common $c>0$ for both signs. For every sufficiently large natural $X$, at least $cX/(\log X)^2$ primes $p\le X$ have all three properties below.

- The successor $2p\pm1$ is prime or has two prime factors counted with multiplicity.
- Every prime divisor $q$ of the successor satisfies $X\le q^7$.
- The next generated term $4p\pm3$ is composite and divisible by five.

The main declaration is **natural_count_at_level**. The corollary **of_elliott_halberstam** takes the analytic assertion in the upstream quantifier order and uses $\theta=3/5$ and $A=3$. Both statements are conditional. Jones asks for prime terms through the exact prescribed length. The successor here can be composite. The earlier unconditional result allows three factors in that successor. [Main theorems](CunninghamSemiprimeSuccessors.lean.in) · [Seed predicate](CunninghamSemiprimeCanonicalStops.lean.in) · [Canonical Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Canonical discrepancy](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean) · [Unconditional three-factor count](ThreeFactorSuccessors.md)

## Sieve margin

Choose $a\ge12$ so that $4a+1<\theta(7a-12)$ and set $x=h^{7a-12}$. Sieve the successor of a prime seed in the terminal residue class modulo five. The lower sieve discards prime divisors below $h^a$. Give a remaining prime $q$ the nonnegative charge $(3a-\lfloor\log_h q\rfloor)_+$. If the successor has at least three prime factors counted with multiplicity, their total charge is at least $9a-(7a-12)$. Terms with a repeated marked prime are controlled by a separate square-divisibility count. [Pointwise charge](CunninghamSemiprimeFactorCharges.lean) · [Multiplicity correction](CunninghamSemiprimeSquareCount.lean.in) · [Weighted cover](CunninghamSemiprimePointCover.lean)

For $a\le i<3a$, the factor band $[h^i,h^{i+1})$ has cost at most
\[
\frac{3a-i}{4a-i-1}\log\!\left(\frac{i+1}{i}\right).
\]
Reflecting $i$ about $4a-1$ in the sum gives total cost at most $(2a+1)(\log 3+1/a)/(4a-1)$. The lower Rosser coefficient leaves a strictly positive margin. Every marked modulus lies below $5h^{4a+1}$, which eventually lies below $x^\theta$. The assumed saving absorbs the progression errors at the $x/(\log x)^2$ main scale. Bracketing arbitrary $X$ between consecutive powers of $h$ yields the count and the seventh-power lower bound on all successor factors. [Band sum](CunninghamSemiprimeBandCost.lean) · [Positive margin](CunninghamSemiprimeBandMargin.lean) · [Distribution estimate](CunninghamSemiprimeDistributionLevel.lean.in) · [Scale count](CunninghamSemiprimeScaleCount.lean.in)

## Replay

Set CHEN_FORMAL to the formal subdirectory of the pinned ChenTheorem checkout. The same driver supports the earlier three- and four-factor counts. [Pinned sieve source](https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal) · [Replay driver](replay-four-factor-stops)

~~~sh
export CHEN_FORMAL
runner="$PWD/research/arxiv/1104.1579/replay-four-factor-stops"
(cd "$FC" && lake env python3 "$runner" CunninghamSemiprimeSuccessors)
~~~

At $X=10^6$, direct factorization gave 6,478 plus-sign seeds and 6,470 minus-sign seeds satisfying the stated arithmetic conditions. Their successors included 3,881 and 3,886 semiprimes respectively. These counts test the predicate at a finite cutoff.

Lean 4.33.1 rebuilt and independently kernel-replayed 66 notebook modules, including both earlier factor-count results. Across 211 axiom reports, the 72 named declarations used at most `propext`, `Classical.choice` and `Quot.sound`. Five reports were axiom-free. All 284 compiler-resolved Formal Conjectures sources matched the pinned Git blobs, with full compiler outputs restored and kernel-replayed for the seven affected modules. The 360 external sieve source and object identities matched their independent kernel receipts.

The live DeepMind Cunningham source matched the pinned blob. Searches of open and closed DeepMind, Open Math Agents and personal notebook issues and PRs found the earlier unconditional three-factor count. Among 27,240 Left to Solve records, the matching names were three OEIS entries and three nested Cunningham subclaims. None gives this conditional two-factor count. [Canonical DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier three-factor count](https://github.com/vincentkoc/solved-conjectures/pull/838)

Codex assisted with the formalization.