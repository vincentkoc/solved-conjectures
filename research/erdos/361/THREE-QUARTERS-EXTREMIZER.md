# The unique extremizer at three quarters for even targets coprime to three

Write $n=2h$ with $3\nmid n$ and $M=\lfloor 3n/4\rfloor$. For every sufficiently large such $n$, exactly one subset of $[1,M]\cap\mathbb Z$ has maximum cardinality subject to avoiding $n$ as a sum of distinct elements. It consists of all multiples of three together with the integers in $[h,M]$ congruent to $h$ modulo three. Its size is
$$
\left\lfloor\frac M3\right\rfloor+\left\lfloor\frac{M-h}{3}\right\rfloor+1 .
$$

StijnC proposed this set and asked whether it was eventually unique in the 17 October 2025 discussion of Erdős 361. Matijasevick subsequently determined the limiting size in these residue classes. The theorem here identifies the maximizing set itself. [Original discussion](https://www.erdosproblems.com/forum/thread/361) · [Matijasevick, Theorem 1.4](https://arxiv.org/html/2611.17205v1)

The threshold matters. At $n=32$ the proposed set has 11 elements. The 12 elements $1,2,4,16,17,18,19,20,21,22,23,24$ also avoid 32. Two of the larger elements already exceed 32, and one of them plus all three small elements reaches at most 31.

## Proof

Put $E=2h-M-1$. In the upper interval $[E+1,M]$, at most one element of each distinct pair $x,2h-x$ belongs to an avoiding set. A competitor as large as the proposed construction must therefore occupy at least $E/3-O(1)$ positions in $[1,E]$. The same lower bound survives after reserving any two summands.

Matijasevick’s arithmetic-progression lemma gives a dense subset of this lower interval whose bounded sums can be represented using distinct elements of the original set. Its greatest common divisor is at most three. For gcd one or two, Freiman’s doubling bound and the interval covering lemmas give a representation of the even target. For gcd three, they represent the needed multiples of three. Applying the latter statement after reserving one or two elements forces every nonmultiple in the competitor to be congruent to $h$ modulo three and to lie in $[2h-M,M]$. [Progression and covering inputs](ODD-EXACT-MAXIMA.md)

Fix the multiples of three and send every other $x$ to $\max(x,2h-x)$. This maps the competitor injectively into the proposed construction. Equality in cardinality forces every multiple of three and $h$ to be present. Any remaining $x<h$ then gives the distinct summands $x,h,h-x$ with sum $2h$.

## Lean proof

`Erdos361.TernaryExtremizers.unique_extremizer` uses the pinned `Erdos361.AvoidsSubsetSum` and `Erdos361.subsetSumAvoidanceNumber` on the original set of positive integers. The declared threshold is existential. [Theorem](Erdos361TernaryOriginalExtremum.lean.in) · [Direct comparisons](ThreeQuartersOriginalComparison.lean.in)

From the repository root, set `FC` to the pinned Formal Conjectures checkout with its Lake dependencies and run

```sh
proof="$PWD/research/erdos/361/replay-odd-maximum"
(cd "$FC" && lake build FormalConjectures/ErdosProblems/361.lean:olean && lake env python3 "$proof" --three-quarters)
```
