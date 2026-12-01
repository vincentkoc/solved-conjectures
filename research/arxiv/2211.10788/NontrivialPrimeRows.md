# Prime scarcity in nontrivial determinant Hosoya rows

Ching, Flórez, Luca, Mukherjee and Saunders ask whether infinitely many rows of the determinant Hosoya triangle are prime-free outside \(r\equiv1\pmod3\). In their one-based coordinates,
\[
 H_{r,k}=F_{k+1}F_{r-k+2}-F_kF_{r-k+1},\qquad 1\le k\le r.
\]
The third column is the pinned sequence \(H_{n+3,3}=F_n+L_{n+1}=U_n\). [Paper, equations (1.4)–(1.5) and section 5](https://arxiv.org/pdf/2211.10788) · [Pinned prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Determinant comparison](HosoyaPrimeRowDeterminants.lean)

For any \(B,K\ge0\) and \(\varepsilon>0\), there is a reduced residue class \(a\bmod D\) in which every row \(r\ge8\) has fewer than \(\varepsilon r\) entries with fewer than \(K\) distinct prime factors above \(B\). Every such row satisfies \(r\equiv2\pmod3\), and its third entry is greater than seven and divisible by seven. Dirichlet’s theorem gives arbitrarily large prime row numbers in this class. [Reduced progression and prime rows](HosoyaNontrivialSparseRows.lean) · [Third-column divisor](HosoyaPrimeRowProgression.lean)

One strictly increasing sequence of prime row numbers works simultaneously for every fixed \(B,K\). Along it the proportion of entries with fewer than \(K\) distinct prime factors above \(B\) tends to zero. In particular, the proportion of prime entries tends to zero, with the number of columns \(r\) as denominator. The estimate allows a positive number of prime entries in every row of the sequence. The paper’s question about whole prime-free rows and DeepMind’s question about infinitely many prime values of \(U_n\) both remain open. [Simultaneous limits](HosoyaRowPrimeScarcity.lean)

## Counting columns

The paper’s Proposition 2.3 supplies the underlying divisibility. If a prime \(q\) divides \(r+2\) and either \(k\) or \(k+1\), then \(F_q\mid H_{r,k}\). The proof verifies the identity directly. For distinct primes \(q\ge5\) the numbers \(F_q\) are pairwise coprime, so their least prime factors are distinct. Only finitely many of these witnesses can be at most \(B\). [Fibonacci factors](HosoyaDeterminantRowDivisors.lean) · [Distinct witnesses](HosoyaRowWitnessPrimes.lean)

Choose a finite set \(S\) of prime indices beyond these exceptions and 24, and put \(Q=\prod_{q\in S}q\). At each \(q\), give the two column residues \(0,-1\) weight one half and all others weight one. If a column hits \(j\) marked residues, its weight is \(2^{-j}\). The total local weight is \(q-1\); the Chinese remainder theorem therefore gives total weight \(\prod_{q\in S}(q-1)\) over one cycle. When \(Q\mid r+2\) and \(r\ge2\), the resulting finite bound for the number of columns with fewer than \(K\) prime factors above \(B\) is
\[
 (r+2)\,2^K\prod_{q\in S}(1-1/q).
\]
Each marked coordinate forces its own prime divisor of the physical entry. The count includes both end columns. [Exact cycle weight](HosoyaColumnResidueWeights.lean) · [Weighted counting](HosoyaColumnScarcity.lean) · [Forced prime factors](HosoyaMarkedColumnFactors.lean) · [Physical row bound](HosoyaRowCompleteCycles.lean)

The divergent prime reciprocal sum makes the product arbitrarily small using only large primes. Combine \(Q\mid r+2\) with \(r\equiv23\pmod{24}\) by CRT. The resulting class is reduced modulo \(24Q\), since any common divisor of \(r\) and \(Q\) divides two and \(Q\) is odd. The recurrence gives \(U_{n+8}\equiv6U_n\pmod7\), and \(U_4=14\) gives the stated proper factor in column three. [Small reduced-residue proportions](HosoyaRowEulerBanks.lean) · [Prime rows](HosoyaPrimeRowProgression.lean)

## Verification

A clean Lean 4.33.1 run rebuilt and independently kernel-replayed all 12 notebook modules, including the comparison with the pinned declaration and the 43-name axiom audit. Two of the 66 axiom reports were axiom-free. All other reports used only `propext`, `Classical.choice` and `Quot.sound`. The replay verified 282 recursively resolved DeepMind sources at `f606af160664c5a10952e9a957b100a1cd45bbeb` and 1,410 corresponding compiler-object components.

Independent arithmetic checked all 5,050 determinants through row 100 and the full column-weight distributions for 26 sets of prime indices. Across 578,734 physical columns of 26 prime rows it checked 322,464 forced prime divisibilities. A separate search with the 35 odd primes below 50,000 whose Fibonacci rank divides 2,520 left at least 302 uncovered column residues in every nontrivial row class modulo 2,520. Each tested class therefore retained uncovered columns. Duplicate checks covered the live canonical file, its issue and PR, Left to Solve, Open Math Agents, the personal notebook and the pending research. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaPrimeRowDeterminants)
~~~

Codex assisted with the formalization.
