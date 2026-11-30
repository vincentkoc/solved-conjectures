# A power bound and convergent reciprocal sum for decimal Keith numbers

Let $K$ be the decimal Keith numbers. Write the digits of $N\ge 10$ in reading order and repeatedly append the sum of the last $d$ terms, where $d$ is the number of digits. Membership means that one of the appended terms equals $N$. For every real $s>\log_{10}8$,
$$
 \sum_{N\in K}N^{-s}<\infty,\qquad
 \#\{N\in K:N\le X\}\le C_s X^s\quad(X\ge1).
$$
In particular, the reciprocal sum converges. The shell estimate gives at most $1440d^2 8^d$ decimal Keith numbers with exactly $d\ge128$ digits. The infinitude of $K$ remains open. [Pinned DeepMind predicate and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/KeithNumber.lean)

Klazar and Luca proved $\#K(X)\ll X/\sqrt{\log X}$ by counting digit strings and explicitly observed after Theorem 1.2 that their bound leaves reciprocal convergence undecided. DomTheDeveloper formalized that upper bound in OMA. The power estimate here uses a congruence between decimal prefixes and aligned binary intervals. [Klazar and Luca, *Counting Keith Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Klazar/klazar15.pdf#page=3) · [OMA formalization of Theorem 1.2](https://github.com/lefttosolve2/open-math-agents/pull/3537) · [OMA infinitude reduction](https://github.com/lefttosolve2/open-math-agents/pull/119246)

## Why the congruence saves a power

Index the sequence $v_i$ from zero. Each window has length $d$ and sum $S_i=v_{i+d}$. The identity $v_{i+d+1}+v_i=2v_{i+d}$ follows by shifting the sum one step. Suppose two seeds agree in their first $r+1$ digits. At every index $k(d+1)+j$, $0\le j\le r$, their terms agree modulo $2^{j+1}$. To see this, subtract the two recurrences. At each successive block, the difference at position $j$ is twice the preceding difference minus the previous block's difference at $j$. Induction on the block and then the position gives the divisibility, starting at position zero with reduction modulo two. [Prefix congruence](KeithDecimalPrefixCongruence.lean)

A window sum can at most double per step. Over $1\le j\le d$ steps, each new term is still in the window when the next one is formed, giving $S_{i+j}\ge2^{j-1}S_i$. Combining these bounds with $S_0\le9d$ and $10^{d-1}\le N<10^d$ puts any hit $S_m=N$, for $d\ge128$, at $m=3d+4+r$, with
$$
 2(r+1)\le d,\qquad 10^d\le1440d\,8^d 2^r .
$$
The index of the output term is therefore $m+d=4(d+1)+r$. [Window growth](KeithDecimalWindowGrowth.lean) · [Index inequalities](KeithDecimalIndexBand.lean)

Fix this $r$. Two $d$-digit integers in the same interval $[u2^{r+1},(u+1)2^{r+1})$ agree in their first $r+1$ decimal digits. Indeed, each of those place values is divisible by $2^{r+1}$, since $2(r+1)\le d$. If both integers realize a hit at the specified index, the congruence forces them to have the same remainder modulo $2^{r+1}$. Their quotients already agree, so the two integers coincide. As $2^{r+1}\mid10^d$, there are at most $10^d/2^{r+1}$ possibilities for this $r$. The index inequality and the at most $d$ choices of $r$ give the shell estimate. [Injection](KeithDecimalValueFibers.lean) · [Shell count](KeithDecimalCount.lean)

The $d$-digit contribution to the power sum is bounded by $1440\cdot10^s d^2(8/10^s)^d$ for $d\ge128$. The tail converges for $10^s>8$, and there are finitely many shorter integers. Each member up to $X$ contributes at least $X^{-s}$, giving the stated count. [Power sums](KeithDecimalReciprocals.lean) · [All cutoffs](KeithDecimalOriginalCount.lean)

## Source comparison and replay

The public declarations are in `KeithNumber.DecimalCounts`. The theorems `original_count` and `original_reciprocals` use the pinned `KeithNumber.IsKeithNumber` directly. The first counts a `Set.ncard` at each integer cutoff, and the second uses the unrestricted reciprocal indicator on the naturals. The equivalence `original_type` checks the exact type of the infinitude conjecture by reflexivity. The proofs use the original decimal window iterator. No proof of infinitude is used.

An independent Lean 4.33.1 replay rebuilt the pinned host and all eight notebook modules from source. All nine objects passed kernel checking. The 21 named axiom reports contain only `propext`, `Quot.sound` and `Classical.choice`. Replay the dependency closure in the pinned Lake environment with `lake env python3 "$runner" KeithDecimalOriginalCount`.
