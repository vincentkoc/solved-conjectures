# Composite blocks among the base-17 minimal-prime candidates

Let $F(n)$ be the integer with base-17 digits $15,1$ followed by $n$ copies of $9$. Bright, Devillers and Shallit isolated this family in their classification of minimal primes. The pinned question asks whether any $F(n)$ is prime and minimal under deletion of digits. An existing reduction restricts the arithmetic existence question to exponents $6s+3$. [Original study](https://cs.uwaterloo.ca/~cbright/reports/mepn.pdf) · [Pinned question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/MinimalPrime.lean) · [Digit reduction](https://github.com/lefttosolve2/open-math-agents/pull/19942) · [Digit-subsequence proof](https://github.com/lefttosolve2/open-math-agents/pull/24131)

Fix nonnegative integers $r,e,Y$, a positive integer $d$, a width $W$, and a desired number $K$ of distinct prime factors per term. There are nonnegative $b$ and positive $h$, and **$WK$ pairwise distinct primes** $P_{ij}>Y$, such that
\[
 P_{ij}\mid F\big(6(r+d(b+ht)+ei)+3\big)
 \qquad(t\ge0,\ 0\le i<W,\ 0\le j<K).
\]
The primes stay fixed as $t$ varies. Taking $e=1$ and $K=2$ gives arbitrarily long blocks of composite terms among the retained exponents, with starts in any prescribed positive-step progression. The same theorem holds for exponents $r+d(b+ht)+ei$ without the outer factor six or shift three. [Block theorems](MinimalPrimeF19Blocks.lean)

The starts have an explicit count in terms of the resulting period. For all $T\ge b$ and $N\ge0$, at least $\lfloor N/h\rfloor$ parameters $u$ in $(T,T+N]$ admit distinct prime certificates for all the terms $F(6(r+du+ei)+3)$. The theorem supplies a positive lower density for each fixed choice of parameters. The existence of a minimal prime in the family remains open. [Translated count and canonical exclusions](MinimalPrimeF19IntervalCount.lean)

## Proof

The pinned expression satisfies $16F(n)+9=4105\cdot17^n$, $F(n+1)=17F(n)+9$ and $17\nmid F(n)$. For any positive $M$ coprime to 17, Euler’s theorem at modulus $16M$ shows that $\varphi(16M)$ is an exponent period for $F$ modulo $M$. [Identities and literal type comparison](MinimalPrimeF19Periods.lean)

To obtain a fresh prime on a progression starting at $a$, put $U=F(a)$ and let $A$ be a product of primes to avoid, omitting 17. Pass to a subprogression on which $F(n)\equiv U\bmod UA$. A sufficiently large term has $F(n)=Uv$ with $v>1$ and $v\equiv1\bmod A$. Any prime factor of $v$ lies outside the forbidden set. Applying the period congruence again fixes that prime divisor on a further progression. [Fresh divisor](MinimalPrimeF19FreshFactors.lean) · [Persistent large divisor](MinimalPrimeF19LargeFactors.lean)

Apply this construction successively to a finite collection of affine exponents with positive slopes. At each step require the new prime to exceed all previous ones. Restricting the parameter to a subprogression preserves the previous divisibilities. Taking $K$ copies of each of $W$ exponent sequences yields the displayed block. [Simultaneous certificates](MinimalPrimeF19Simultaneous.lean)

The open arithmetic reduction asks for a **prime** among the retained terms. Its algebraic rewriting also uses the scaled identity above. [Arithmetic reduction](https://github.com/lefttosolve2/open-math-agents/pull/145101) · [Identity proof](https://github.com/lefttosolve2/open-math-agents/pull/145151)

The declarations are in `MinimalPrime.F19Blocks`. Replay `MinimalPrimeF19IntervalCount` using the [notebook runner](../../../scripts/replay-research) in the pinned Lake environment.

The independent Lean 4.33.1 replay rebuilt seven modules and checked fifteen named axiom reports. Every reported axiom belongs to `propext`, `Classical.choice` or `Quot.sound`.
