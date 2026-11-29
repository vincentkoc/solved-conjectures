# Simultaneous factor concentration at growing Cunningham heights

For a prime seed $p$, let $T_i^\pm(p)=2^ip\pm(2^i-1)$ be the two Cunningham recurrences. Write $\omega(T)$ for the number of distinct prime divisors of $T$. At height $H$, write $e_i^\pm(p,H)$ for the number that divide neither the seed nor any other positive site of either orbit through $H$.

Fix nonnegative integers $A,J$ and a real $\delta>0$. Set $L=\log\log x$ and $W=L^{1/2+\delta}$. There exists $C=C(A,J,\delta)>0$ such that, for every sufficiently large $x$ and every integer $0\le H\le L^A$, at most $C\pi(x)/L^J$ primes $p\le x$ fail any of the inequalities
$$
L-W\le e_i^\pm(p,H)\le\omega(T_i^\pm(p))\le L+W
\qquad(1\le i\le H).
$$
In particular, the same exceptional set at a given height works for all sites and both signs. The range $0<\delta<1/2$ gives a sublinear deviation from the mean. The declaration is `CunninghamChain.OrbitConcentration.polylog_height_concentration`. [Unconditional theorem](CunninghamOrdinaryMovingConcentration.lean.in) · [Quantitative estimate](CunninghamPolylogConcentration.lean)

Each seed can also be tested at its own scale. Put $L_p=\log\log p$, $H_p=\lfloor L_p^A\rfloor$, and let $E$ be the primes failing the preceding inequalities with $L=L_p$ and $H=H_p$. Then $\sum_{p\in E}1/p<\infty$. The declaration `summable_exceptional_prime_reciprocals` gives this stronger form of rarity. [Seed-dependent comparison](CunninghamIntrinsicSeedScale.lean) · [Reciprocal summability](CunninghamIntrinsicReciprocalSum.lean)

The earlier simultaneous result treated heights $o(L)$ with fixed relative error. The joint Gaussian law applies to fixed finite families of sites. Here both the height and the number of tested sites may grow as any fixed power of $L$, and the exceptional prime proportion decays faster than each fixed inverse power of $L$. Jones asks for infinitely many prime seeds with a prime at all initial sites of each prescribed length and a nonprime successor. Those infinitude questions remain open for lengths at least two. [Earlier normal order](PrimeOrbitFactorOrder.md) · [Fixed-site Gaussian law](PrimeOrbitJointGaussian.md) · [Jones's exact predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Proof

At any one prime modulus keep a singleton reduced class. Independent uniformly sampled units give independent centered Bernoulli variables. If their variance sum is at most $V\ge1$, scaling by $2\sqrt V$ in the exponential-moment bound gives a centered moment of order $2K$ at most $2e(2K)!V^K$. This bound is uniform in the chosen classes and moduli. The ordinary prime input uses Bombieri–Vinogradov to transfer that estimate up to the cutoff $\lfloor x^{1/(4(2K+1))}\rfloor$. [Product moment](CunninghamMovingSiteMoments.lean) · [Residue model](CunninghamMovingResidueMoments.lean) · [Prime transfer](CunninghamMovingPrimeMoments.lean)

The lower test keeps only primes exceeding $2\cdot4^H$. Two distinct positive sites cannot have the same root beyond that determinant bound, so each counted prime factor is private. Removing all smaller primes costs at most $\log(2H+1)+O(1)$ in reciprocal-totient mass. The upper test counts every small prime with an admissible unit root for the site. A site grows at most as fast as $2^H(p+1)$, so the discarded large factors are bounded in number at each fixed moment order. A union bound over the $4H$ tests gives an exceptional fraction of order $H L^K/W^{2K}$. Choosing $2K\delta\ge A+J$ yields the claimed saving. [Height cost](CunninghamMovingHeightMass.lean) · [Prime-seed union bound](CunninghamMovingSeedDeviations.lean) · [Both orbit tests](CunninghamMovingOrbitTests.lean)

For $2^n\le p<2^{n+1}=x$, the centers $\log\log p$ and $\log\log x$ differ by at most $\log 2$. A sample estimate with exponent $1/2+\delta/2$ therefore covers the seed-dependent failures with exponent $1/2+\delta$. The saving with $J=2$ and Chebyshev's upper bound for $\pi(x)$ bound the reciprocal contribution of the block by $O(1/(n(\log n)^2))$. Summing over $n$ proves convergence. Granville and Soundararajan develop moment methods for sieve sequences, and Ford studies prime factors of shifted primes. [Dyadic comparison](CunninghamExceptionalDyadicWeights.lean) · [Summable majorant](CunninghamExceptionalReciprocalBounds.lean) · [Granville–Soundararajan](https://dms.umontreal.ca/~andrew/PDF/ErdosKac.pdf) · [Ford](https://arxiv.org/abs/2408.03803)

## Verification

Independent integer factorization checked 18,700 site and height combinations for all 550 primes through 4,000 at five heights. The lower test selected 3,722 private factors. Enumerating all 480 reduced-unit choices for moduli $3,5,7,11$ gave centered moments $2399/3600$, $5392799/4320000$, and $39729931199/9331200000$ at orders two, four and six.

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`, and Jonas Whidden's Bombieri–Vinogradov proof `7a1748306e026825ed6a5555516cc2f28989b2ac`. Set `FC` and `BV` to the pinned checkouts. [External prime-counting theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Dependency pins](PrescribedTerminalPrimes.md#scope-and-replay)

~~~sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=CunninghamOrdinaryMovingConcentration
proof="$snapshot/research/arxiv/1104.1579/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
~~~

A fresh build and independent LeanChecker replay covered 49 proof modules and a separate audit module naming all 25 new public theorems. The 117 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. All 284 compiler-resolved Formal Conjectures sources matched the pin. The 916 external source hashes matched the independently replayed Bombieri–Vinogradov closure.

The live DeepMind statement matched the pinned blob. Its issue and two PRs concern the exact-chain conjectures. Searches found no matching growing-height concentration formalization in Open Math Agents. The LTS solved index contained 21,576 records, including three Cunningham reductions with different statements. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [First statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Second statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [LTS solved feed](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
