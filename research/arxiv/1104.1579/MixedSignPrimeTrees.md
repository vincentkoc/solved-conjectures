# Prime patterns on a branching Cunningham tree

Start at a prime $p$ and read a finite word of signs from left to right. At each sign replace $q$ by $2q+1$ or $2q-1$. Fix a sign $s$ and a desired number $m$. There is a finite set $K$ of more than $m$ depths, containing zero, with the following property. For every height $H$ there are arbitrarily large prime seeds $p$ for which a word of length at most $H$ ends at a prime **exactly when every sign is $s$ and the length belongs to $K$**. The empty word gives the seed. The same set $K$ works for every $H$. The seed can depend on $H$. Intermediate nodes on a word may be composite. [Word theorem](CunninghamMixedSignPrimeWords.lean.in) · [Binary coordinates](CunninghamBranchingDescendants.lean)

## Counts and the choice of depth

From the seed $n+1$ the $2^h$ words at level $h$ have values $2^hn+2i+1$, with $0\le i<2^h$. Their rational roots are distinct even across levels because each numerator is odd. Any fixed, sufficiently large admissible finite set of these rows has a subset $U$ of more than $m$ rows that occurs as the exact prime set throughout a growing tree. Here admissible means that each prime has a parameter residue avoiding divisibility at every selected row. The remaining rows are made composite by disjoint prime allocations in the Maynard presieve. [Node polynomials and canonical orbit formulas](CunninghamBranchingNodes.lean) · [Residue construction](CunninghamBranchingPresieve.lean) · [Uniform counts](CunninghamBranchingPrimeCounts.lean.in) · [Recurring exact set](CunninghamExactBranchingPatterns.lean.in)

Write $W(N)$ for the presieving modulus and $h(N)=\lfloor\log_2(\#\{q:q\mid W(N),\ q\text{ prime}\})/4\rfloor$. The available height $h(N)$ tends to infinity. Both monochromatic paths are admissible. Re-root at the first prime of the recurrent pattern on the chosen path, at depth $d$, with the affine seed transformation $X=aN+b$. In arbitrarily large windows $(X,2X]$ the number of qualifying prime seeds is at least $\gamma X/(1+\log(3X))^E$, with $\gamma>0$ and $E$ fixed. The tested height is $h(\lfloor(X-b)/a\rfloor)-d$ (truncated at zero), which also tends to infinity. [Re-rooting](CunninghamSpinalCoordinates.lean) · [Prime-seed count](CunninghamPrimeSeedTrees.lean.in)

The pinned Jones predicates require consecutive primes along a single prescribed sign until exact termination. This result allows gaps between prime depths and tests every other word in the binary tree. The choice of $K$ is existential. Both unconditional Jones infinitude conjectures remain open. [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Conjugate centers with a permanent cover](AsymmetricPrimePatterns.md) · [Quantitative unequal-slope sieve](UnequalSlopePrimeReturns.md)

## Verification

Lean 4.33.1 rebuilt 61 proof modules and a named-audit module. All 62 passed independent kernel replay. The 129 axiom reports covered all 24 audited declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The external source manifests matched the previously replayed 190 PrimeGapsLib and 916 Bombieri–Vinogradov modules.

The live Jones file matched the pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. The [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/4765) and [Open Math Agents reductions](https://github.com/lefttosolve2/open-math-agents/pull/25441) concern pure first- or second-kind chains. The [Left to Solve registry](https://www.lefttosolve.com/api/solved?source=deepmind) listed three Cunningham subproblems. Searches of DeepMind, Open Math Agents, the personal notebook and PrimeGapsLib found no matching theorem on exact branching prime words. The notebook's [asymmetric cyclic exceptions](https://github.com/vincentkoc/solved-conjectures/pull/612) concern multiplicative order.

An independent enumeration of all 31 nodes through height four found 102 first-kind and 91 second-kind prime seeds through 400,000 having at least three prime depths exclusively on that path. At seed 26,189 the first-kind prime depths are 0, 1, 2 and 3. At seed 6,421 the second-kind prime depths are 0, 1 and 3.

Use the pinned external packages and Lake environment in the [unequal-slope replay instructions](UnequalSlopePrimeReturns.md).

```sh
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner" --tree)
```

Codex assisted with the formalization.
