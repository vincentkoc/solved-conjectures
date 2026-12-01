# Exact subset-sum avoidance for odd targets

For each real $0<c\le 1$, there is an integer threshold depending on $c$ such that every odd $n$ above it satisfies

$$
f_c(n)=\left\lfloor\frac{\lfloor cn\rfloor}{2}\right\rfloor.
$$

Here $f_c(n)$ is the maximum cardinality of a subset of $[1,\lfloor cn\rfloor]\cap\mathbb Z$ with no subset summing to $n$. This is Mateo Matijasevick's [Conjecture 9.4](https://arxiv.org/html/2611.17205v1#S9), an explicit odd-target question within [Erdős 361](https://www.erdosproblems.com/361). The paper's Theorem 1.4(i) already proves $f_c(n)/n\to c/2$ along odd $n$. Its Theorem 1.1 includes the exact endpoint $c=1$. For $0<c<1$ the assertion here is eventual equality of integers. For example, $c=2/3,n=11$ admits the four-element avoiding set $\{1,2,6,7\}\subseteq[1,7]$. A threshold really is needed.

## Formal statements

* `Erdos361Odd.exact_odd_maximum` uses [DeepMind's pinned extremum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/361.lean) directly.
* `Erdos361Odd.conjecture_nine_four` uses [the author's original statement layer](https://github.com/matejasevick/erdos361/blob/27f45e7f84894993c1471e952608319aebc53eee/Erdos361/Statement.lean). The paper defines subset sums using nonempty subsets. The empty subset has sum zero, so for every positive target `source_extremum` identifies the paper’s extremum with DeepMind’s. Both final theorems quantify over the original real parameter and all sufficiently large odd natural targets. The unrestricted all-target value question in DeepMind's declaration has broader scope.

## Proof

Write $M=\lfloor cn\rfloor$. All even elements of $[1,M]$ avoid an odd target and give the proposed lower bound. At $c=1$, an avoiding set omits $n$ and contains at most one element from each pair $\{x,n-x\}$ in $[1,n-1]$.

For $0<c<1$, fix natural $J,K$ so that $M\le J(n-M)$ and $n\le KM$ for all sufficiently large $n$. Given a set $A\subseteq[1,M]$ with more than $\lfloor M/2\rfloor$ elements, reserve one odd element $a$. Apply the author's Roth good-core theorem to $A\setminus\{a\}$ with a fixed large supply of symmetric pairs at each chosen midpoint. For all sufficiently large $M$ it supplies $G$ whose deficit $e=\max(0,M-2|G|)$ satisfies $100(J+1)e\le 3M$. In particular $16e+100\le M$ and $M+3e+10\le n$. The gcd of the positive elements of $G$ is at most two since $d|G|\le M$.

For gcd one, put $L=\max G$ and $B=G\cup\{0\}$. Freiman's doubling bound gives $|B+B|\ge\min(L+|B|,3|B|-3)$. Thus $2|B+B|\ge 3L-3e-6$. The dense interval covering lemma applied to $B+B\subseteq[0,2L]$, with both endpoints present, puts $n$ in a bounded sum of copies of $B$. Removing zeroes gives a representation by at most $2(3K+2)$ elements of $G$ with repetition. The author's good-core replacement lemma turns it into a subset of the original $A\setminus\{a\}$ with the same sum.

For gcd two, $G/2$ is nearly full in its own interval. The same dense covering lemma, now applied directly after adjoining zero, represents $(n-a)/2$ with a bounded number of normalized summands. The choice $n\ge M+3e+10$ places this target beyond the initial holes even if $a=M$. Lift the summands, restore distinctness inside $A\setminus\{a\}$, then put $a$ back. This contradicts avoidance in either case.

## Dependencies and credit

The Roth-based extraction and the conversion of bounded repetitions into distinct elements come from [Matijasevick's Asymptotics module](https://github.com/matejasevick/erdos361/blob/27f45e7f84894993c1471e952608319aebc53eee/Erdos361/Asymptotics.lean), following Alon's method. The Freiman large-diameter and small-diameter bounds, together with the dense interval covering lemma, use the author's [Freiman](https://github.com/matejasevick/erdos361/blob/27f45e7f84894993c1471e952608319aebc53eee/Erdos361/Freiman.lean) and [Covering](https://github.com/matejasevick/erdos361/blob/27f45e7f84894993c1471e952608319aebc53eee/Erdos361/Covering.lean) modules. The additional step here reserves an odd element before extraction and uses the gcd dichotomy with a deficit small relative to both $M$ and $n-M$.

The supplemental MIT-licensed input is pinned at `27f45e7f84894993c1471e952608319aebc53eee`. Covering and Statement are byte-identical. The compatibility check replaces the renamed Mathlib complementary-filter cardinality lemma in the affected files and retains Asymptotics lines 26–395, with its used imports, namespace, and declarations. The staged files match these transformations of the pinned Git blobs byte for byte. The upstream file still contains the placeholder for the general all-target question. The axiom checks below apply to the two odd-target proofs and their supporting declarations.

## Verification

Lean 4.33.1 independently replayed thirteen modules, comprising the original DeepMind problem, five supplemental modules and seven proof modules. The new objects matched the development objects byte for byte. Across the five supplemental and seven proof modules, all 80 named reports used only standard axioms. Both final statements were checked on the fresh objects. The qualification SHA-256 is `d176cfdea1286ac1c6e7c5d4aeea9a18bae571322cfc0a0f5ad1a6819d17a689`.

## Replay

From this repository’s root, set `FC` to the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb) with its Lake dependencies, then run

```sh
proof="$PWD/research/erdos/361/replay-odd-maximum"
(cd "$FC" && lake build FormalConjectures/ErdosProblems/361.lean:olean && lake env python3 "$proof")
```

The [replay script](replay-odd-maximum) stages the seven proof files and five [MIT-licensed inputs](matijasevick/LICENSE) under their original Lean names. It replays each module in the kernel and runs [the comparison with both original extrema](HostComparison.lean.in).
