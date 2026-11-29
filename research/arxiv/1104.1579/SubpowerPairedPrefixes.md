# An asymptotic for rough paired Cunningham prefixes

Fix $k=n+1$. For each prime seed $p$, let $P_k(p)$ be the product of the first $k$ terms of both Jones recurrences, including the common seed twice. Let $D_k$ be the fixed divisor of these integer products at positive seeds. Write $S_n(X,z)$ for the number of primes $p\le X$ such that no prime $q\le z$ divides $P_k(p)/D_k$. For every function $z:\mathbb N\to\mathbb N$ tending to infinity with $z(X)^B\le X$ eventually for every fixed positive integer $B$,
$$
 S_n(X,z(X)) \sim C_n\,\frac{\pi(X)}{(\log z(X))^{2n}}
             \sim C_n\,\frac{X}{\log X\,(\log z(X))^{2n}}.
$$
The coefficient $C_n>0$ is independent of the cutoff function. The proof is unconditional and includes $n=0$. It counts quotients with large prime factors. Jones's original conjectures additionally require primality of every prefix term and compositeness of the next one. The earlier two-sided order bound applies to a particular fixed-power cutoff, outside the range of this asymptotic. [Exact limit](CunninghamPairedSubpowerCount.lean.in) · [Fixed-power count](PowerRoughPairedPrefixes.md) · [Canonical Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## The coefficient

Set $H=\max(2^{n+1},\,8(2n)^2+4n+n+3)$ and $W=\prod_{q\le H}q^{v_q(D_k)+1}$, with all products over primes. Let $A$ consist of the unit classes modulo $W$ at which the prefix product attains the minimum valuation at every $q\le H$. These conditions depend only on the residue class. Simultaneous attainment gives $|A|>0$. Above $H$, the nonseed terms forbid exactly $2n$ distinct unit classes at each prime $q$. With $M(z)=\prod_{q\le z}(1-1/q)^{-1}$, the coefficient is
$$
 C_n=\frac{|A|}{\varphi(W)}e^{-2n\gamma}
       \lim_{z\to\infty} M(z)^{2n}\!
         \prod_{H<q\le z}\left(1-\frac{2n}{q-1}\right).
$$
The normalized products decrease for $z\ge H$ and are bounded below by $1/2$. Mertens' product theorem supplies the factor $e^{-2n\gamma}$. [Primitive classes](CunninghamPrimitiveResidueClasses.lean) · [Positive Euler limit](CunninghamPairedEulerConstant.lean) · [Mertens normalization](CunninghamPairedMertensNormalization.lean.in)

## Counting the survivors

A Bonferroni sieve in a fixed reduced progression allows arbitrary precision. At depth parameter $t$, its total relative truncation error is bounded by $2^{-t-1}$. The last band is cut off exactly at $z(X)$. For each fixed precision, the subpower hypothesis keeps the moduli within the range of Bombieri–Vinogradov, whose error is negligible compared with the progression mass. Summing over $A$ counts every seed above $z$ exactly once. At most $z+1$ seeds can differ below the cutoff, also negligible on this scale. Ordinary prime counting then gives the second normalization. [Tuned sieve](CunninghamTunedProgressionSieve.lean) · [Single progression limit](CunninghamProgressionAsymptotic.lean) · [Summing the classes](CunninghamMovingClassLimit.lean) · [Prime number theorem](CunninghamPrimeCountingNormalization.lean.in)

An integer check enumerated all 9,592 primes up to 100,000. For prefix lengths 2 through 5 and cutoffs 7, 19 and 43, the quotient test agreed at every seed above the cutoff with the test on unit classes modulo the relevant prime powers. At cutoff 43, the four survivor counts were 744, 111, 15 and 4. The finite products times $\pi(100000)$ gave 744.10, 109.40, 19.72 and 5.00.

## Replay

Use the pinned Formal Conjectures checkout, the Bombieri–Vinogradov checkout and its compiled dependencies, and the two Mertens source files in the pinned Tau Ceti port. The driver checks the input hashes, builds and kernel-replays the two extra modules, overlays their disjoint package paths, then rebuilds the new limit and the earlier fixed-power count. [Distribution source and dependency manifest](PrescribedTerminalPrimes.md#scope-and-replay) · [Mertens sources](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/PrimeNumberTheoremAnd/Erdos970) · [Replay driver](replay-paired-subpower)

~~~sh
runner="$PWD/research/arxiv/1104.1579/replay-paired-subpower"
(cd "$BV" && lake build Solution)
objects=$(cd "$BV" && lake env printenv LEAN_PATH)
sources=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env python3 "$runner" "$PORT_LEAN/vendor" "$objects" "$sources")
~~~

Lean 4.33.1 independently rebuilt and kernel-replayed 85 notebook modules. The 440 axiom reports covered 75 explicitly audited declarations. Four reports had no axioms. All others used only `propext`, `Classical.choice` and `Quot.sound`. All 288 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, including top-level imports. The measured imports used the 916-source Bombieri–Vinogradov closure and two source-disjoint Tau Ceti modules, independently kernel-replayed at Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The live Cunningham declarations matched the pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Left to Solve listed three related reductions among 26,169 solved records. DeepMind and Open Math Agents returned the integer-chain statements and reduction threads. The preceding personal result proves upper and lower bounds at a fixed power cutoff. The focused searches found no matching subpower asymptotic with a common positive coefficient in those indexes. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/25441) · [Fixed-power bounds](https://github.com/vincentkoc/solved-conjectures/pull/860) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
