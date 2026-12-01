# Global ordering for almost all prime-root ranks

Let $p_i$ be the zero-based $i$th prime and $u_i=p_i^{1/(i+1)}$. Among the first $N$ ranks, only $O(N/\log N)$ fail one of the comparisons $u_i>u_j$ with $j>i$ or $u_j>u_i$ with $j<i$. The partner ranges over **all** natural numbers, including ranks beyond the cutoff. In particular the ranks satisfying every such comparison have ordinary density one. The question whether all ranks satisfy them remains open. [Prime-root theorems](FiroozbakhtRootMargins.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Firoozbakht.lean)

For every fixed $\varepsilon>0$, the same $O_\varepsilon(N/\log N)$ bound counts the ranks touching even one pair $i<j$ that fails
$$
 (j+1)\bigl(\log u_i-\log u_j\bigr)>
 (1-\varepsilon)(j-i)\log u_i.
$$
For $0<\varepsilon<1$ this gives a positive separation. The identity behind the estimate is $(j+1)(\log u_i-\log u_j)=(j-i)\log u_i-\log(p_j/p_i)$. The proof uses the equality between the two prime predicates in the catalog and mathlib. The theorem `canonical_iff` compares the literal type of the catalog conjecture with absence of *all* exceptional ranks. [Exact transfer and counts](FiroozbakhtRootMargins.lean)

## Counting both endpoints

Write $w_i=\log p_i$. Chebyshev’s upper and lower prime-counting bounds give $p_{2i}\le64p_i$ for all sufficiently large $i$. Consequently a chord with $j\ge 2i$ and large $i$ has $w_j-w_i<\varepsilon(j-i)\log u_i$. Each of the finitely many smaller starting ranks also satisfies that bound eventually, since $w_j/(j+1)\to0$. Thus every failing pair touching $[N,2N)$ lies in $[\lfloor N/2\rfloor,4N]$ for all sufficiently large $N$. [Chebyshev bound](FiroozbakhtPrimeDoubling.lean) · [Long comparisons](FiroozbakhtLongComparisons.lean) · [Endpoint localization](FiroozbakhtInversionLocalization.lean)

The total increase of $w$ across this larger interval is at most $4\log 64$. A failing pair uses an average increase of at least $\varepsilon\log N/(6N)$ per index. Choosing disjoint intervals greedily gives separate bounds for their starting and ending ranks. Together they bound the number $B_\varepsilon(N)$ of exceptional ranks in $[N,2N)$ by $\varepsilon\log N\,B_\varepsilon(N)\le48N\log 64$. Dyadic summation gives the asserted bound at every cutoff, with a constant depending on $\varepsilon$. [Greedy counts](FiroozbakhtMaximalSecants.lean) · [Dyadic estimate](FiroozbakhtDyadicExceptions.lean) · [All cutoffs](FiroozbakhtDyadicSummation.lean)

Jakimczuk’s Theorem 1.4 establishes the Firoozbakht inequality for almost all **consecutive** prime pairs. The count above controls every comparison involving the same rank simultaneously. Visser verified finite ranges using maximal prime-gap tables. An OMA reduction splits the original conjecture at rank 50. Its finite range has a checked proof by dogaozden, and the tail remains open. [Jakimczuk (2017)](https://www.m-hikari.com/imf/imf-2017/5-8-2017/p/jakimczukIMF5-8-2017.pdf) · [Visser (2019)](https://www.mdpi.com/2227-7390/7/8/691) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/70884) · [Checked finite range](https://lefttosolve.com/p/Firoozbakht.firoozbakht_conjecture.R1.H1)

From the pinned Formal Conjectures Lake environment run `lake env python3 "$runner" FiroozbakhtRootMargins`, with `runner` set to the notebook replay script. The independent check rebuilds the catalog source and seven notebook modules and audits 19 named declarations.
