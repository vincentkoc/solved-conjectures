# Ordinary prime counts for logarithmic gaps in both Cunningham orbits

Fix $c\ge0$. A positive lower fraction of all primes $p$ have both of the following properties.

- For every integer $1\le j\le c\log p$, the $j$th iterate from $p$ is composite under each of the maps $x\mapsto2x+1$ and $x\mapsto2x-1$.
- No prime reaches $p$ by any positive number of iterations of either map. Each orbit keeps its sign throughout.

The denominator is the ordinary number $\pi(X)$ of primes up to $X$. The fraction is bounded below by a fixed positive number at **every sufficiently large endpoint**. The bound may depend on $c$. The earlier logarithmic-radius theorem gave a lower bound on a Dirichlet-weighted prime mass. The earlier ordinary density-one theorem covered radii $o(\log p)$. [Ordinary count theorems](CunninghamLogGapPrimeProportions.lean.in) · [Dirichlet mass](JointLogarithmicGaps.md) · [Sublogarithmic radii](OrbitIsolation.md)

## Progressions and intervals

Write $G_c$ for the primes satisfying both gap conditions. Given $\varepsilon>0$, one can choose a positive modulus $W$ and a reduced residue $A$ such that, eventually in $X$,
\[
 \frac{\#\{p\le X:p\in G_c,\ p\equiv A\bmod W\}}{\pi(X)}
 \ \ge\ \frac{1-\varepsilon}{\varphi(W)}.
\]
The limiting fraction of all primes in this progression is $1/\varphi(W)$. Taking $\varepsilon=1/2$ gives the positive lower fraction for $G_c$.

There is also a uniform interval result. Given $0<\theta<1$, the progression can be chosen so that for every sufficiently large $M$ and **every** $N\ge M$ with $\pi(N)-\pi(M)\ge\theta\pi(N)$, the same lower bound holds with $M<p\le N$ in the numerator and $\pi(N)-\pi(M)$ in the denominator. Here $W,A$ may depend on $c,\varepsilon,\theta$. [Core proofs](CunninghamOrdinaryOrbitGaps.lean)

For $c=1$, direct iteration gives 165 qualifying primes out of 9,592 up to 100,000, and 94 out of 4,459 in $(50{,}000,100{,}000]$. The backward test reverses each affine map while the predecessor is integral and greater than one. These counts use all seeds and make no numerical estimate of the progression supplied by the theorem.

## Proof

The earlier sieve constructs a progression on which at most $\delta Y/\log Y$ parameters up to $Y$ have a prime return before the cutoff. On passing from parameters to primes, the resulting sum of $\log p$ for returning primes below $X$ is eventually at most $4\delta X/W$. The selected-prime count comparison makes the difference between that logarithmic sum and the corresponding count times $\log X$ sublinear in $X$. The prime number theorem then bounds the ordinary fraction of returning primes by $24\delta/W$. [Progression sieve](CunninghamLogarithmicReturnCounts.lean) · [Logarithmic sum bound](CunninghamProgressionReturnMass.lean) · [Removal of prime weights](../theta-sum/ThetaNaturalPrimeMeans.lean)

The primes with an ancestor already have relative density zero. Removing them, the returning primes and the finitely many seeds $p\le W$ from the reduced class gives the cumulative bound. For an interval, use the cumulative lower bound at $N$ and the upper count of the whole progression at $M$. Choosing the cumulative error $\varepsilon\theta/2$ absorbs both endpoint errors because the interval contains at least $\theta\pi(N)$ primes.

The pinned Jones predicates also require a prime seed followed by prime terms up to a prescribed stopping site. For $c>0$ and $p$ large enough, the first successor here is composite for both signs, so these seeds give length one. The question of infinitude at arbitrary prescribed length and the exact ordinary density at positive logarithmic radius remain open. Jones studies finite integer chains and their polynomial analogues. The later paper on extended Cunningham orbits studies paths from fixed initial values. [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579) · [Walking to Infinity](https://math.colgate.edu/~integers/y78/y78.pdf)

## Replay

The three ordinary-count declarations in `CunninghamChain.OrbitIsolation` are `positive_lower_logarithmic_gaps`, `ordinary_clean_progression` and `ordinary_clean_intervals`. Their core versions take the fixed-progression von Mangoldt asymptotic as an explicit hypothesis. The separate module discharges it using `WeakPNT_AP` from PNT+ at `55270df807213fc3584523d09e0311d7dc073ff5`. The environment pins Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. [PNT+ theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean#L4025-L4051) · [Source and axiom audit](../theta-sum/NATURAL-PRIME-MEAN.md)

Run the focused notebook replay with `CunninghamOrdinaryOrbitGaps`. For the unconditional specialization, take a snapshot from the notebook root and set `FC` and `PNT_CHECKOUT` to the pinned checkouts with the Wiener module built. A fresh build and independent kernel replay covered all 54 notebook modules, including the unconditional specialization. All six new theorem reports use only `propext`, `Classical.choice` and `Quot.sound`. [Notebook replay](../../README.md#replay)

```sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=CunninghamLogGapPrimeProportions
proof="$snapshot/research/arxiv/1104.1579/$module.lean"
cp "$proof.in" "$proof"
pnt_path=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_PATH)
pnt_src=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$pnt_path" "$pnt_src" "$snapshot" "$module")
```

DeepMind and Open Math Agents issue and PR searches and the Left to Solve solved records returned no matching ordinary prime-count formalization. Codex assisted with the Lean proofs. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Related PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA search](https://github.com/lefttosolve2/open-math-agents/issues?q=Cunningham+logarithmic) · [LTS records](https://lefttosolve.com/api/solved?source=deepmind)
