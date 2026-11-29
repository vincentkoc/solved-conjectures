# Normal order of the number of prime factors on both Cunningham orbits

For a prime seed $p$, put $T_j^\pm(p)=2^jp\pm(2^j-1)$. Given an integer depth $H$, call a prime divisor of $T_j^\pm(p)$ **exclusive** if it divides neither $p$ nor any other one of the $2H$ terms at indices $1,\ldots,H$ of the two orbits. Let $e_j^\pm(p,H)$ count those divisors, and let $\omega$ count all distinct prime divisors.

Fix any function $H(X)=o(\log\log X)$ with nonnegative integer values, and any $\varepsilon>0$. Outside a set of $o(\pi(X))$ prime seeds $p\le X$, **every** index $1\le j\le H(X)$ satisfies, for both signs,
$$
 (1-\varepsilon)\log\log X\ \le\ e_j^\pm(p,H(X))
 \ \le\ \omega(T_j^\pm(p))\ \le\ (1+\varepsilon)\log\log X.
$$
In particular, the same leading coefficient applies to the factors exclusive to a site and to all its factors. The estimate holds for a growing depth such as $\lfloor\sqrt{\log\log X}\rfloor$, and permits nonmonotone $H$. The Lean declaration is `CunninghamChain.PrivateFactors.simultaneous_normal_order`. [Unconditional theorem](CunninghamPrimeOrbitNormalOrder.lean.in) · [Combined exceptional set](CunninghamSimultaneousFactorOrder.lean)

The pinned first- and second-kind terms satisfy precisely these affine formulas at positive seeds, including $p=2$. Jones asks for infinitely many prime seeds with a prescribed initial run of primes and a nonprime successor. The result here describes how the two orbits factor at typical prime seeds. The infinitude assertions at prescribed lengths $k\ge2$ remain open. Earlier notebook results give composite stretches in clusters of consecutive primes and squarefree prefixes at selected seeds. [Pinned Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579) · [Consecutive clusters](GrowingIsolatedClusters.md) · [Squarefree prefixes](SquarefreePrefixesAtPrimeSeeds.md)

## Why most of the factors are exclusive

Two distinct positive sites give affine forms $ap+c$ and $ep+f$ with $af-ec\ne0$. Its absolute value is at most $2ae\le 2\cdot4^H$. Every common prime divisor divides this determinant. Beyond this cutoff a divisor can occur at just one site, and at each site such a prime selects one invertible residue class for the seed. [Determinants](CunninghamPrivateFactorDeterminants.lean) · [Canonical recurrences](CunninghamPrivateFactorSites.lean) · [Exclusive divisor classes](CunninghamPrivateFactorResidues.lean)

Choose $y=\lfloor X^{1/8}\rfloor$. For each selected prime $q\le y$, hitting its unit class has model weight $1/(q-1)$. If $\mu$ is the sum of these weights, the total squared deviation of the hit counts over prime seeds up to $X$ is at most
$$
 \pi(X)\mu+(3+2\mu)\sum_{k\le y^2} E(X,k),
$$
where $E$ is the maximum prime-counting discrepancy over reduced classes modulo $k$. The degree-two expansion uses only singleton and pair counts. Each product of two distinct primes occurs twice in the ordered pair sum, so ordinary Bombieri–Vinogradov bounds the total error uniformly in all the chosen classes. [Variance identity](CunninghamPrimeSeedVariance.lean) · [Semiprime sum](CunninghamSemiprimeBudget.lean) · [Prime-seed estimate](CunninghamPrimeResidueVariance.lean) · [Distribution scale](CunninghamPrivateFactorScales.lean)

For the lower bound, removing the primes through $2\cdot4^H$ loses at most $2H+1$ from $\mu$ by summing on dyadic intervals. The remaining mean is at least $\log\log X-O(H+1)$. Chebyshev's inequality and a union over $2H$ sites give a vanishing exceptional fraction because $H=o(\log\log X)$. [Lower mass](CunninghamPrivateFactorMass.lean) · [Finite deficit](CunninghamPrivateFactorDeficit.lean) · [Density estimate](CunninghamPrivateFactorDensity.lean)

For the upper bound, include every unit class up to $y$ that divides a given term. The full mean is at most $\log\log X+O(1)$ by the prime Euler product and a telescoping correction. Apart from $2$ and the seed, each divisor through $y$ gives a hit. Eventually every sampled term is at most $y^{48}$, hence has at most 48 further distinct prime divisors. The same variance estimate controls the other tail. Ford gives a related Hardy–Ramanujan bound for the number of prime factors of a shifted prime. [Upper mass](CunninghamPrivateMassUpper.lean) · [Divisor count](CunninghamAllFactorCount.lean) · [Term size](CunninghamOrbitSampleSize.lean) · [Upper tail](CunninghamPrivateFactorSurplus.lean) · [Ford](https://www.ford126.web.illinois.edu/wwwpapers/HR_shift.pdf)

## Verification and replay

An integer sieve checked all 3,245 prime seeds through 30,000 at depths 1, 3 and 5. It compared 58,410 iterates with the affine formulas, checked exclusivity by direct gcd for 42,074 occurrences above the determinant cutoff, and checked 133,157 unit-class hits. These finite computations exercise the predicates at small seeds.

DeepMind's live Cunningham file matched the pinned source. The LTS records concern the canonical infinitude declarations. The OMA hits for distinct prime factors concern Erdős 1052 and Cunningham tables of factorizations. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind)

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and DeepMind `f606af160664c5a10952e9a957b100a1cd45bbeb`. The unconditional module applies the checked natural-endpoint adapter to the ordinary prime-counting theorem from `kimihiro64/bombieri-vinogradov` at `7a1748306e026825ed6a5555516cc2f28989b2ac`. From the notebook root, with `FC` and `BV` pointing to their pinned checkouts, run the following commands. [External proof](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Dependency pins](PrescribedTerminalPrimes.md#scope-and-replay)

```sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=CunninghamPrimeOrbitNormalOrder
proof="$snapshot/research/arxiv/1104.1579/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
```

An independent build kernel-replayed all 21 notebook modules, including the unconditional application. All 48 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The 284 transitive Formal Conjectures sources matched the pin, and all 916 external source hashes matched the previously kernel-replayed closure.

Codex assisted with the formalization.
