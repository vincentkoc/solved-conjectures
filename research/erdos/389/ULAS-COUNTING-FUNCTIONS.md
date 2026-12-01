# Ulas’s counting functions for consecutive products and central binomial coefficients

Let $S_s(x)$ count the positive integers $k\le x$ for which $(s+1)\cdots(s+k)$ divides $(s+k+1)\cdots(s+2k)$. For some constant $c>0$ and every sufficiently large real $x$,

$$
S_2(x)-S_1(x)\ \ge\ c\,\frac{x^{1/3}}{\log x}.
$$

The difference is nonnegative for every real $x$. This proves the $n=1$ case of Maciej Ulas’s Question 2.8(d), which asks whether $|S_{2n}(x)-S_{2n-1}(x)|$ tends to infinity for every $n\ge1$. The pairs with $n\ge2$ remain open here. With the indexing in the Formal Conjectures statement, $S_1$ and $S_2$ start their products at 2 and 3. [Ulas, Question 2.8(d)](https://doi.org/10.1142/S1793042112501497) · [Erdős 389, original formal statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/389.lean)

## The two counting problems

Let $Z_r(x)$ count integers $r<t\le x$ for which $t(t-1)\cdots(t-r)$ divides $\binom{2t}{t}$. This is Ulas’s second counting function and the divisibility predicate in Erdős 396. For every integer $H\ge1$, put

$$
\delta_H=\frac{\log 2}{16H\log(2H)},\qquad
C_H=4(2H+1)(2+6H)+3H+1.
$$

For every real $x\ge1$, every $0\le r<H$ and both $s=2r+1,2r+2$,

$$
|S_s(x)-Z_r(x)|\le C_H x^{1-\delta_H}.
$$

Thus $S_{2r+1}$, $S_{2r+2}$ and $Z_r$ have the same natural density whenever one of the three has a natural density. For $r=0$, Ford and Konyagin’s Theorem 1 gives that density, $c_1\approx0.114$, for $Z_0$. Consequently $S_s(2x)/(2S_s(x))\to1$ for $s=1,2$, answering these two instances of Ulas’s Question 2.8(c). The Lean comparison accepts the published density theorem as an explicit premise for this last consequence. The power-saving estimate for all $r$ and the first-pair signed divergence are unconditional. [Ulas, Questions 2.8 and 3.7](https://doi.org/10.1142/S1793042112501497) · [Ford–Konyagin, Theorem 1](https://arxiv.org/abs/1909.03903) · [Erdős 396](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/396.lean)

Write $t=s+k$ for a length $k$ tested in $S_s$. Its condition becomes $\binom{2t}{s}\mid C_t$. Splitting the odd and even terms in $(2t)(2t-1)\cdots(2t-s+1)$ shows that at each prime $p>2(r+1)$, the two binomial divisibility tests and the falling-product test agree. The July 2026 Erdős Problem a Day analysis localized failures of the forward shift to small primes and compared large-prime tests with Erdős 396 in its $n=30$ computation. [Shift analysis and computational antecedents](https://www.erdosproblemaday.com/day/389-shift-lemma-refuted)

For the remaining primes $p\le2H$, a single exceptional set works for every $r<H$. Fix an integer $a\ge0$ with $(2H)^{16Ha}\le X$. Discard any $H\le t<X$ for which $p^{a+1}$ divides one of the $2H$ consecutive factors ending at $2t$, or fewer than $2Ha$ of the lowest $16Ha$ base-$p$ digits force carries when $t$ is doubled. Outside this set the $p$-adic valuation of the entire descending product is at most $2Ha$, and Kummer's theorem gives at least $2Ha$ factors of $p$ in $C_t$. Counting the deep divisibilities by arithmetic progressions and the deficient digit strings by their weights bounds the discarded count by $(2H+1)(2+6H)X/2^a$. Taking $a=\lfloor\log X/(16H\log(2H))\rfloor$ and accounting for the different endpoints gives the stated inequality. [Common exceptional set](Erdos389PairedUniformExceptions.lean.in) · [Real-cutoff estimate and density equivalence](Erdos389UlasPairedCounts.lean.in) · [Ford–Konyagin transfer](Erdos389UlasFirstDensity.lean.in)

The displayed definition of $Z_r$ includes $t=1$ for $r=0$ and $t=2$ for $r=1$. Table 4 of the paper starts those rows at 2 and 210. From $2^5$ through $2^{14}$, counting the boundary values gives exactly one more entry in each of the first two columns of Table 5. All ten $S_s$ columns in Table 3 agree at the same cutoffs. [Ulas, Tables 3–5](https://doi.org/10.1142/S1793042112501497)

## Proof of the first-pair gap

Write $C_t=\binom{2t}{t}$. Pair length $k$ at offset 2 with length $k+1$ at offset 1 and put $t=k+2$. The two tests become $t\mid C_t$ and $2t\mid C_t$, respectively. Up to a single endpoint, the count gap therefore counts those $t$ for which $C_t/t$ is an odd integer. At $t=2$ the quotient is 3, which also pays for the possible endpoint loss.

Take $Q=2^\ell$, $D=Q-1$ and $t=QDv$, with $v$ prime in $(3Q/4,4Q/5]$. The two binary blocks of $Dv=Q(v-1)+(Q-v)$ are complements. Kummer’s theorem gives $\nu_2(C_t)=\ell=\nu_2(t)$. The location of $v$ in the interval forces a carry modulo $v^3$ in $t+t$, giving $v\mid C_t$. It remains to supply the prime powers in $D$.

Choose a fixed $L$ with $1536\varphi(L)\le L$ and let $\ell=Lm$. For all sufficiently large $m$, every prime power $p^e\parallel D$ satisfies $(p^e)^{512}\le Q$. To see this, evaluate the cyclotomic factorization of $X^L-1$ and its derivative at $2^m$. At least one product of all but one cyclotomic factor has $p$-adic valuation at most $\nu_p(L)$. Each omitted factor has size at most $(2^m+1)^{\varphi(L)}$. The existence of a suitable $L$ follows by summing totients over the divisors of a factorial and using the divergence of the harmonic series.

For each $p^e\parallel D$, take $a=\lfloor\log_p(Q)/16\rfloor$ and inspect $8a$ base-$p$ digits of $(QD/p^e)v$. Enough high digits force $e$ carries. The proportion of residue classes failing this sufficient test is at most $2^e(5/6)^{8a}$. A finite Selberg sieve bounds the number of prime candidates in each rejected class. Summing over $p\mid D$ uses $\sum_{p\mid D}\log p\le\log D$. The prime number theorem supplies enough primes in the original interval to leave at least $Q/(100\log Q)$ survivors. They give distinct $t\le Q^3$. Consecutive choices of $Q$ have the fixed ratio $2^L$, so monotonicity of the count of odd quotients gives the bound at every sufficiently large cutoff.

Ulas’s Theorem 2.2 proves infinitude of $S_1$ and the inclusion $S_1-1\subseteq S_2$. His Proposition 2.4 shows that the extra lengths are even, and Theorem 3.2 relates a shifted $S_1$ to central-binomial divisibility. Pomerance studies shifted divisors of $C_t$. Ford and Konyagin prove positive natural density for $t^j\mid C_t$ for every fixed positive $j$. Here the count difference requires the extra condition that $C_t/t$ be odd. The formal proof uses Kummer’s carry count, the notebook’s finite Selberg sieve, and the formal prime number theorem in the Wiener module. [Ulas](https://doi.org/10.1142/S1793042112501497) · [Pomerance](https://math.dartmouth.edu/~carlp/catalan5.pdf) · [Ford and Konyagin](https://arxiv.org/abs/1909.03903) · [Formal prime number theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

## Verification and replay

The declarations `Erdos389.Ulas.paper_counts_ordered`, `.paper_signed_limit` and `.paper_signed_growth` use the original real cutoffs and positive integer lengths. A separate integer calculation reproduced both columns of Ulas’s Table 3 at every dyadic cutoff from $2^5$ through $2^{18}$. At $2^{18}$ the counts are 30,027 and 30,542. [Formal endpoints](Erdos389UlasPaperCounts.lean.in) · [Source comparisons](UlasOriginalComparison.lean.in)

Independent verification used Lean 4.33.1. The first-pair proof has a 27-module kernel replay. The combined proof revalidated those inputs and replayed the 11 additional modules, including the original Erdős 396 source. It also revalidated 15 pinned external inputs. Both import orders passed the same 239 named declaration checks, including 138 names from the proof modules. Of these 239 declarations, 18 use no axioms. The others use only Lean’s standard axioms. All 16 typed source comparisons passed. The command below rebuilt and kernel-checked all 53 modules from source, including the external inputs, and reproduced both declaration audits. The combined qualification digest is `332924dd77dd808c3dbcfb6d3b090baf3c0babca393b98918e9aa7fd743de91b`.

Set `FC`, `PNT` and `ARCHITECT` to the three source checkouts below. From the notebook root, run the replay in the pinned Formal Conjectures Lake environment with its built dependencies. The command stages the external sources in a temporary directory and checks their Git blobs before compiling. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb) · [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5) · [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect/tree/0f5bc0209ae02a7fb0cfe7d113d4094542cee221)

~~~sh
proof="$PWD/research/erdos/389/replay-ulas-counts"
(cd "$FC" && lake env python3 "$proof" "$PNT" "$ARCHITECT")
~~~
