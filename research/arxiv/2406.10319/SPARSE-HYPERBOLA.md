# A sparse obstruction for Pittel’s stable-matching hyperbola

At tolerance $\varepsilon=1/1000$, uniformly over $0\le p\le 14/(5n)$, the probability of Pittel’s original hyperbola event is eventually at most $4{,}800{,}000/n$. Its supremum over that interval tends to zero. The event and probability law are the pinned DeepMind definitions. The full conjecture asks for a sharp threshold above $9\log^2(n)/(4n)$, with estimates on both sides. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2406.10319/StableMatchingHyperbola.lean)

For each nonempty preference row, mark its last admissible column. Write $E$ for the number of admissible pairs, $U$ for the number of nonempty rows and $D$ for the number of distinct marked columns. Every admissible partial matching satisfies $Q+U\le E+D$ for its original total wife rank $Q$. A matched row that misses its last choice loses at least one rank unit. Matching injectivity limits the number of last choices used to $D$. Covering the right endpoint $t=3/2$ therefore requires
$$
(3/2-\varepsilon)\sqrt{pn^3}\le E+I-Z,
$$
where $I=n-U$ and $Z=n-D$.

Under the original market law the rows are independent. With $a=1-(1-p)^n$, each row marks a specified column with probability $a/n$. Writing $e=n^2p$, $i=n(1-p)^n$, and $v=n(1-a/n)^n$, the counts $E,I,Z$ have means $e,i,v$ respectively. The events that distinct columns are unmarked have nonpositive covariance. Chebyshev’s inequality on the three counts gives an explicit finite estimate: for $n\ge1$ and $z>0$, if $e+i-v+3z\le (3/2-\varepsilon)\sqrt{pn^3}$, then the event has probability at most $(e+i+v)/z^2$.

More generally, whenever $np_n\to c$ and
$$
c+e^{-c}-\exp(e^{-c}-1)<(3/2-\varepsilon)\sqrt c,
$$
the same event has probability $O(1/n)$. The uniform result uses a chord bound on $[1,14/5]$ and the edge count below mean degree one.

Pittel’s Theorem 1.6 treats the distinct regime $p=c\log^2(n)/n$ for fixed $0<c<1$. The prior OMA reduction includes a $16/n$ sparse estimate for $p\le1/n$. Other reductions treat finite nets and the high-probability side. The lower-side range proved here has a fixed multiple of $1/n$. [Pittel, Theorem 1.6](https://arxiv.org/pdf/2406.10319) · [Sparse reduction](https://github.com/lefttosolve2/open-math-agents/pull/3820) · [Finite-net reduction](https://github.com/lefttosolve2/open-math-agents/pull/8326) · [High-side reduction](https://github.com/lefttosolve2/open-math-agents/pull/143879)

The declarations below belong to `Arxiv.«2406.10319».RankCollisions`.

| Declaration | Scope |
| --- | --- |
| [`original_sparse_limit`, `uniform_sparse_bound`](PittelUniformSparse.lean) | Original supremum tends to zero and uniform explicit bound. |
| [`sparse_window`](PittelCollisionWindow.lean) | Rate under the strict limiting mean-degree inequality. |
| [`finite_endpoint`](PittelFiniteEndpoint.lean) | Finite estimate with all three actual means. |
| [`matching_budget`](PittelMatchingBudget.lean) | Rank inequality for every admissible partial matching. |

Independent kernel replay checked 17 modules and 50 fully qualified reports, all using only standard axioms. Replay `PittelUniformSparse` with the [notebook runner](../../../scripts/replay-research) at the pinned Formal Conjectures revision.
