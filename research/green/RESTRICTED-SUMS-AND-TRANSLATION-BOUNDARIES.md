# Restricted sum-avoiding subsets and translation boundaries

Let $A$ be a finite set of integers. Write $M(A)$ for the largest size of a subset $S\subseteq A$ such that $x+y\notin A$ for all **distinct** $x,y\in S$. For a nonzero integer $t$, put $k=|(A+t)\setminus A|$. This is the number of maximal runs of $A$ along the shift $|t|$, including runs of one point. The finite bounds use the original quantity `Green2.maxRestrictedSumAvoidingSubsetSize`. [Pinned Green 2](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/2.lean)

## Finite and asymptotic bounds

For each such shift the following inequality holds, with $\lfloor\log_2 0\rfloor$ interpreted as zero for the empty set:
$$|A|\le 2(\lfloor\log_2 k\rfloor+2)(4M(A)+1)k.$$
For odd $t$ it improves to $|A|\le(4M(A)+1)k$. The coefficient $4$ is asymptotically sharp in this second estimate. For $m\ge1$, the interval $[1-2m,2m-1]$ has $4m-1$ points, one run for $t=1$, and $M(A)=m$. Its last $m$ positive points attain the maximum. The labels $\min(|x|,2m-1-|x|)$ lie in $[0,m-1]$ and separate every pair in any admissible subset. [Finite estimates](Green2ShiftBoundaryBound.lean) · [Exact interval maximum](Green2SymmetricIntervalOptimum.lean)

For all sufficiently large $n$, the literal conclusion $M(A)\ge(\log n)^{100}$ holds for every $n$-point $A$ with a nonzero shift satisfying $40k(\log n)^{101}\le n$, or an odd shift satisfying $5k(\log n)^{100}\le n$. The proof allows any natural logarithmic exponent in place of $100$. Green's unrestricted question allows **all** $n$-point sets. Sanders proved an unconditional bound of order $(\log n)^{1+c}$ for an absolute $c>0$. [Canonical restricted transfer](Green2RestrictedGrowthTransfer.lean) · [Sanders](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/erdosmoser-sumfree-set-problem/6F2D1E5B15357F3FBCFCFDF6E0440A49) · [Formalized Sanders bound](https://github.com/lefttosolve2/open-math-agents/pull/27472)

## Why the parity of the shift matters

Write $h=|t|$, take residues modulo $h$, and let $n_r$ and $k_r$ count points and run starts in residue $r$. The basic estimate is
$$2n_r\le n_{2r}+(2M(A)+1)k_{2r}+2M(A).$$
For points $x$ of residue $r$ with $2x\in A$, mark $2x$ and its predecessor $2x-h$. These two lists occupy opposite parities in the same residue progression. A missing predecessor is a run start. For the other points $x$, group together those with the same number of run starts at or below $2x$ in residue $2r$. If $x<y$ in one group and $x+y\in A$, a run must start strictly after $2x$ and by $x+y$. This contradicts the common count. Each of the at most $k_{2r}+1$ groups therefore has at most $M(A)$ points. [Midpoint gaps](Green2MidpointRunGaps.lean) · [Residue estimate](Green2DoubledResidueFibres.lean)

When $h$ is odd, doubling is injective, so the estimate can be summed once. In general each fibre of multiplication by $2^j$ has at most $2^j$ elements. Iterate the estimate from the occupied residues, of which there are at most $k$. At a depth with $2^j$ at least twice their number, the remaining term is absorbed into the left side. This proof gives an upper bound on the logarithmic loss for even shifts. Its necessity remains open here. [Finite multiplicities](Green2FiniteDoublingMultiplicity.lean) · [Iteration](Green2IteratedFibreBudget.lean)

## Verification and comparison

Lean 4.33.1 independently rebuilt and kernel-replayed seven modules. The 43 named declaration reports include the private label and auxiliary inequalities. Their axiom dependencies matched the development objects and the comparison with the pinned source, and used only `propext`, `Classical.choice` and `Quot.sound`. The comparison checks the formal restricted-pair definition and the original quantifier order. Its upstream inventory included 282 source files and 1,410 object components. An exhaustive test covered all 8,191 nonempty subsets of $[-6,6]$ and shifts $1$ through $12$, including 425,023 occupied residue fibres. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/890) · [OMA Green 2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/113728) · [Left to Solve](https://www.lefttosolve.com/p/Green2.green_2)

From the pinned formal-conjectures checkout, with `NOTEBOOK` set to the personal notebook checkout, run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green2RestrictedGrowthTransfer Green2SymmetricIntervalOptimum`.
