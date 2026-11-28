# Ordinary prime counts for the first square in a Cunningham prefix

For a prime seed $p$, write $T_i(p)$ for site $i$ of either Cunningham recurrence, with $T_0(p)=p$. Define $P_k(p)=\prod_{i<k}T_i(p)$. The fraction of all primes $p\le X$ for which $P_k(p)$ is squarefree converges to the same explicit Euler product $\delta_k$ for both signs. Convergence is uniform in $k$. The complete distribution of the first site contributing a square to the product converges in total variation. [Ordinary counting proof](CunninghamSquarefreeNaturalCounts.lean) · [Unconditional specialization](CunninghamSquarefreeNaturalLaw.lean.in) · [Local Euler factors](FirstSquareAtPrimeSeeds.md)

More precisely, let $a_{X,k}$ be the number of primes $p\le X$ with $P_k(p)$ squarefree and $P_{k+1}(p)$ nonsquarefree, divided by $\pi(X)$. Then
\[
 \lim_{X\to\infty}\sum_{k\ge1}
    \left|a_{X,k}-(\delta_k-\delta_{k+1})\right|=0.
\]
This controls the counting error even for a set of first-failure sites chosen separately at each endpoint. The earlier Euler product was verified for the logarithmic Dirichlet mass as the real exponent decreases to one. Here the denominator is the ordinary count of primes up to the inclusive endpoint.

As a finite check, among the 9,592 primes up to 100,000, counts for the first-kind squarefree products of lengths two, three and four are 7,165, 6,399 and 3,544. The second-kind counts are 7,157, 6,398 and 3,482. These use squarefreeness of each term and coprimality with the preceding product.

## Proof

For a finite set of prime squares, the passing seeds form a union of reduced residue classes modulo their product. The prime number theorem in fixed arithmetic progressions gives each such class its ordinary proportion. The earlier finite CRT mass calculation identifies the proportion with the product of the local factors. For primes $q>L\ge 2^k+2$, a square obstruction must occur within one site because a repeated visit to zero modulo $q$ would require $\operatorname{ord}_q(2)\le k$. The notebook's square-divisor sieve bounds the omitted prime proportion eventually by $6528k/L$. Sending $L$ to infinity gives the fixed-length limit. Monotonicity and $\delta_k\to0$ give uniformity in $k$. [Finite mass and Euler product](CunninghamSquarefreeEulerDensity.lean) · [Large-square bound](CunninghamPrimeSquareTails.lean)

The empirical site masses telescope to at most one. The limiting masses are nonnegative and sum to one. The pointwise minimum of the empirical and limiting masses converges at each site and is dominated by the summable limiting law. Its sum therefore tends to one, forcing the total absolute error to tend to zero. [Normalization](CunninghamSquarefreeWaitingTime.lean)

The canonical predicates require prime terms before the stopping site. A square may enter a prefix product through a repeated prime in two individually squarefree terms. Neither Jones prime-chain infinitude theorem follows from this law. Checks against the pinned and live DeepMind source, its issue and PRs, Open Math Agents and the Left to Solve solved records found the canonical statements and related reductions. They yielded no matching ordinary-count formalization. Codex assisted with the proof. [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Related PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA search](https://github.com/lefttosolve2/open-math-agents/issues?q=Cunningham+squarefree) · [LTS solved records](https://lefttosolve.com/api/solved?source=deepmind)

## Replay

`CunninghamSquarefreeNaturalCounts` uses explicit count hypotheses for the reduced progressions and for $\pi(X)\log X/X$. The separate module `CunninghamSquarefreeNaturalLaw` discharges both using the notebook count adapter and the PNT+ theorem `WeakPNT_AP` at revision `55270df807213fc3584523d09e0311d7dc073ff5`. Both builds pin Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The conclusions in `CunninghamChain.NaturalSquarefreeLaw` have no analytic hypothesis. [PNT+ theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean#L4025-L4051) · [Count adapter and dependency audit](../theta-sum/NATURAL-PRIME-MEAN.md) · [Notebook replay](../../README.md#replay)

The Cunningham closure was rebuilt from source and all 14 modules were independently kernel-replayed. The unconditional specialization and its prime-count adapter also passed kernel replay. All 67 named axiom reports across the two checks used only `propext`, `Classical.choice` and `Quot.sound`, including `WeakPNT_AP` and every new exported theorem.

For the core, run the focused notebook replay with `CunninghamSquarefreeNaturalCounts`. For the full law, take the notebook snapshot below from its repository root. Set `FC` to the pinned Formal Conjectures checkout. Set `PNT_CHECKOUT` to the pinned PNT+ checkout with the Wiener module built.

```sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
proof="$snapshot/research/arxiv/1104.1579/CunninghamSquarefreeNaturalLaw.lean"
cp "$proof.in" "$proof"
pnt_path=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_PATH)
pnt_src=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" CunninghamSquarefreeNaturalLaw
' sh "$pnt_path" "$pnt_src" "$snapshot")
```
