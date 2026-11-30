# A bounded suffix must miss the true curling number

For a finite integer list $L$, write $k(L)$ for its curling number and $S(L,n)$ for the list after $n$ canonical extension steps. Let $T_W(L)$ be the last $W$ entries, or all of $L$ if it is shorter. Put
$$
B(W)=W+(W+2)(W+1)^W.
$$
For every initial list, every start $A\ge0$ and every width $W\ge0$, there exists $0\le i\le B(W)$ such that
$$
k(T_W(S(L,A+i)))<k(S(L,A+i)).
$$
For nonempty lists and $W>0$, this says that **every** maximizing repeated suffix at that time occupies more than $W$ entries. The suffix length includes all copies of the repeated block.

There is also a bound on the length of the **individual block** for a trajectory that avoids one. Let $M$ be the maximum of $1$ and the nonnegative parts of the seed entries. For every $A\ge0$ and $r\ge1$, either the trajectory reaches one by time $A+B(Mr)+1$, or some time in $[A,A+B(Mr)]$ has no maximizing block of length at most $r$. Thus any hypothetical nonterminating orbit must repeatedly require long blocks even though its curling numbers stay in the finite seed alphabet. Whether such an orbit exists remains open. [Pinned curling-number conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean#L125-L131)

## Proof

A suffix has curling number at most that of its containing list. The last $W$ symbols give the exact number precisely when some maximizing power fits in those $W$ symbols. On an interval of exact predictions, the next suffix state is determined by its predecessor. Every output on that interval belongs to $\{0,\ldots,W\}$.

After $W$ such outputs, a state is a word of length $W$ over that alphabet. Among $(W+1)^W+1$ consecutive states two must agree. If their separation is $p>0$, exact predictions from both states force equal output blocks. Returning to the same state then forces $W+1$ consecutive copies of the same nonempty $p$-symbol block. The true curling number at that endpoint is at least $W+1$, while a $W$-symbol state gives at most $W$. Accounting for the initial $W$ symbols, the first repeated state, and the copies gives the bound $B(W)$.

The curling number after appending a symbol $v$ is at most its new multiplicity: every copy of a maximizing block ends in $v$. A fresh symbol therefore gives one at the next step. Up to the first one the generated symbols belong to the seed, so the curling number is at most $M$ until one step before the endpoint. An attaining block of length at most $r$ then occupies at most $Mr$ entries. Applying the suffix obstruction at width $Mr$ gives the finite alternative.

## Relation to prior work

Chaffin, Linderman, Sloane and Wilks investigate how long the iteration can avoid one, and enumerate finite sequences and their curling numbers. The [upstream finite-maximum and singleton proofs](https://github.com/google-deepmind/formal-conjectures/pull/7049) establish the basic invariants of the canonical iteration. The desk reduction separates trajectories that generate a fresh symbol from those that always reuse symbols. Genbox proved the fresh-symbol case. The quantitative obstruction here applies from every starting time, including on a trajectory that always reuses symbols. [Chaffin et al.](https://arxiv.org/abs/1212.6102) · [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/29044) · [Genbox’s fresh-symbol proof](https://github.com/lefttosolve2/open-math-agents/pull/33132)

## Lean replay

In `Arxiv.«0912.2382».CurlingWindows`, `window_obstruction` and `long_witness` give the suffix bound. The declarations `reach_one_or_long_blocks` and `termination_of_short_run` concern individual block lengths. The declaration `original_type` checks the literal type of the pinned problem. Independent Lean 4.33.1 elaboration and kernel replay checked six modules and ten named axiom reports. The reported axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`.

With `runner` the absolute path to this notebook’s `scripts/replay-research`, run the following in the pinned checkout.

```sh
lake env python3 "$runner" CurlingLongPeriods
```
