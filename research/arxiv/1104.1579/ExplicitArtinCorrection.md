# Artin’s constant in the Cunningham singular series

Let $B_k$ be the Bateman–Horn singular series for the first $k$ affine forms in a Cunningham chain. Both signs have the same $B_k$. Let $A=\prod_{q\ \mathrm{prime}}(1-1/(q(q-1)))$ be the constant in DeepMind’s Artin declaration. Under the Hooley splitting estimate for base two at individual odd prime exponents,
$$
\lim_{k\to\infty}\left(\frac{\log B_k}{k}-\log\log k\right)=\gamma-A .
$$
The same hypothesis gives ordinary relative density $A$ for the canonical set of primes with primitive root two. Extended RH for the splitting fields of $X^q-2$ for odd primes $q$ supplies the estimate. The canonical Hooley hypothesis assumes RH at all squarefree exponents. The conclusions count auxiliary primes and determine a singular series. The unconditional Jones questions on the infinitude of exact chains remain open. [Endpoint and odd-prime RH](CunninghamExplicitArtinCorrection.lean.in) · [Canonical Artin definition](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean) · [Pinned Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Identifying the constant

For a finite set of prime exponents $P$, exclude a prime $p$ if some $q\in P$ divides $p-1$ and $2^{(p-1)/q}=1\pmod p$. Open Math Agents proved that the relative density of the survivors, excluding $p=2$, is the finite Artin product. The coefficients for base two follow by specializing their theorem to $a=a_0=2$, $b=1$. The positive-density limit in the [previous correction](CanonicalHooleyCorrection.md) left the value of that density implicit. [Finite specialization](CunninghamFiniteArtinClasses.lean.in) · [Open Math Agents finite density](https://github.com/lefttosolve2/open-math-agents/pull/50510)

For each cutoff $Y$, unconditional Chebotarev gives a limit for the prime count on $(x,2x]$ after the exclusions $q\le Y$. Summing dyadic increments converts this to the ordinary prime-relative density. Uniqueness identifies it with the finite Artin product $A_Y$. If $d$ is the dyadic density of primitive-root primes and $C$ is the splitting-bound constant, Hooley’s three exception ranges give $d\le A_Y\le d+C/Y$ for $Y\ge2$. Taking the cofinal cutoffs to infinity gives $d=A$. The ordinary-density and singular-series limits now have the same explicit constant. [Dyadic and cumulative counts](CunninghamDyadicFiniteArtin.lean.in) · [Tail bound and limit](CunninghamArtinSieveSqueeze.lean.in) · [Hooley exception estimates](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/SimultaneousPrimitiveRoots/Hooley/GRHMain.lean)

Open Math Agents already gives the general non-power Artin density under the canonical Hooley hypothesis. This proof reuses their finite density and finite-product convergence, and uses the odd-prime splitting estimate for the tail at base two. [Reduction and product limit](https://github.com/lefttosolve2/open-math-agents/pull/11679) · [Canonical Hooley tail](https://github.com/lefttosolve2/open-math-agents/pull/53444)

## Verification

Exact finite arithmetic checked the obstruction sets in three dyadic intervals at cutoffs 2, 5, 23 and 97. Of the 15,876 primes in $(200000,400000]$, exactly 5,935 have primitive root two. The four finite sieves retained 7,959, 6,291, 5,995 and 5,950 primes respectively. In each window the excess was exactly the number of primes whose least obstructing exponent exceeded the cutoff.

Lean 4.33.1 independently rebuilt and kernel-replayed 29 notebook proof modules and a named audit. All 90 axiom reports, including the 19 named declarations, used only `propext`, `Classical.choice` and `Quot.sound`. All 285 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb` and Mathlib matched `0df444a360eaa60ab8c11dca51a86af692955474`. The 522 external source, option and kernel receipts matched the frozen splitting-estimate closure. Both Open Math Agents files were checked against their immutable source hashes, compiled and independently kernel-replayed.

The live Jones and Artin statement files matched their pinned blobs. Open Math Agents already proves the full canonical density formula under Hooley’s squarefree-exponent hypothesis. This specialization imports the finite density and the convergence of the finite product. It obtains the base-two tail from the odd-prime splitting bound and applies the result to both Cunningham singular series. The preceding notebook result identified the constant through the primitive-root density. [Finite density](https://github.com/lefttosolve2/open-math-agents/pull/50510) · [Product limit](https://github.com/lefttosolve2/open-math-agents/pull/11679) · [Earlier Cunningham limit](https://github.com/vincentkoc/solved-conjectures/pull/844) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

~~~sh
runner="$PWD/research/arxiv/1104.1579/replay-hooley-correction"
(cd "$FC" && lake env python3 "$runner" --explicit-artin)
~~~

The optional `--archive` selects a local copy of the pinned simultaneous-primitive-roots tarball. For an offline finite sieve, `--oma-sources` takes a directory containing `CunninghamArtinFiniteSieveInput.lean` and the reduction under its original `OMAReductions/` module path. The driver verifies both source hashes before compiling. [Replay driver](replay-hooley-correction)

Codex assisted with the formalization.
