# Distinct prime divisors at sparse Lucas–Fibonacci indices

Write \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\). Let \(B(X)\) count the distinct primes dividing a whole term \(U_q\le X\) at a **prime index** \(q\le\lfloor\log_2 X\rfloor\). For all sufficiently large integer \(X\),
\[
 B(X)\ \ge\ \frac{\log X}{8704\log\log X}.
\]
Every prime counted is at most \(X\). Both the size cutoff and the finite index cutoff apply to each witness. The proof is unconditional and the constant is explicit. This lower bound leaves the natural density of these divisors and the infinitude of prime values open. DeepMind's question asks for infinitely many primes equal to \(U_n\), at arbitrary natural indices. [Lean theorem](HosoyaSparseFactorSamples.lean) · [Pinned sequence and prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

For any \(r\ge0,d\ge1,N\ge1\), choose **any** set \(T\subseteq[N,2N)\) of integer sites and any finite bank \(S\) of primes. Put \(u_t=U_{r+dt}\). Then
\[
 \sum_{t\in T}\frac{\sum_{p\in S}v_p(u_t)\log p}{\log u_t}\le16|S|.
\]
The bound holds even if both sets are selected after factoring the terms. It also applies to the lower Hosoya diagonal through its existing growth and common-divisor bounds. For \(\epsilon>0\), at most \(16|S|/\epsilon\) selected sites have an \(S\)-free cofactor smaller than \(u_t^{\,1-\epsilon}\). In particular a bank of \(o(|T|)\) primes accounts for a vanishing mean logarithmic share, however sparse \(T\) is in the interval. The earlier mean bound compares the bank with the length of the full progression. [Absolute budget](HosoyaDyadicPrimeBudgets.lean) · [Cofactor exceptions](HosoyaSparseFactorSamples.lean) · [Earlier full-progression estimate](PrivateFactorMass.md)

There is a simultaneous assignment to the selected terms: one can choose one prime divisor of each term so that no prime is chosen more than sixteen times. More generally, if the eligible factors of each term carry a share of at least \(\theta>0\), an assignment with at most \(K\) uses per prime exists whenever \(K\theta\ge16\). To see this, apply the share bound to each subset of sites with the union of its eligible factors as the bank. Give each eligible prime \(K\) distinct labels and apply Hall's theorem. [Prime assignments](HosoyaSparsePrimeAssignments.lean)

## Why a single prime costs only a linear amount

Let \(r_1\) and \(e\) be the first return indices for \(p\) and \(p^2\) on \(F_{dj}\), and let \(a=v_p(F_{de})\). Outside multiples of \(e\), the order is at most one and vanishes off the multiples of \(r_1\). At positive multiples \(ek\) the exact order is \(a+v_p(k)\), including at \(p=2\). Summing the last term costs at most \(v_p(\lfloor L/e\rfloor!)\le\lfloor L/e\rfloor\). The elementary bound \(F_m\le2^m\) then gives
\[
 \sum_{j=1}^L v_p(F_{dj})\log p\le3dL\log2
\]
uniformly in \(p,d,L\). A single maximal site accounts for the remaining prime power in the selected Hosoya terms, by the earlier gap-divisibility bound. [Sharp orders](HosoyaSharpFibonacciOrders.lean) · [Factorial estimate](HosoyaFibonacciFactorialMass.lean) · [Earlier window comparison](HosoyaPrimePowerLayers.lean) · [Sanna on Lucas-sequence valuations](https://doi.org/10.1080/00150517.2016.12427821)

For the counting result, Chebyshev's elementary bounds give at least \(N/\log(16N)\) prime indices in \((N,16N]\) for all sufficiently large \(N\). Applying the interval share estimate to these sites bounds the number of sites by 136 times the number of available prime divisors. Take \(N=\lfloor\lfloor\log_2 X\rfloor/32\rfloor\). Murty, Séguin and Stewart's Theorem 2.1 gives a linear lower bound on the number of distinct primes in a full prefix of a nondegenerate binary recurrence. The witnesses here are restricted to prime indices. [Prime-index interval](HosoyaPrimeSampleLogCount.lean) · [Murty, Séguin and Stewart](https://arxiv.org/pdf/1711.06410#page=2)

## Verification

Independent integer recurrence checks verified 21,600 prime/step/index valuation profiles and their prefix budgets, plus 135 choices of adaptive prime banks. The fifteen primes through index 47 supplied 21 distinct prime divisors. The pinned and live upstream file had the same blob. Searches of DeepMind, Left to Solve, Open Math Agents and the personal notebook covered sparse factor shares, prime-index divisors, bounded representatives and lower counts. The published mean-share and prime-parameter density estimates have different index sets or denominators. [Source issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Lean 4.33.1 independently rebuilt and kernel-replayed 19 notebook modules. The source audit checked all 282 recursively resolved Formal Conjectures files against the pin. The replay produced 109 axiom reports covering all 31 named comparisons. One report was axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`.

From the pinned Formal Conjectures Lake environment, pass `HosoyaSparseFactorSamples` to the [focused notebook replay](../../README.md#replay).

Codex assisted with the formalization.
