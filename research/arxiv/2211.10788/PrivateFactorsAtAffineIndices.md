# Private prime factors of Hosoya values at affine indices

Let $U_i=F_i+L_{i+1}$ and $V_i=F_i+L_{i-1}$. A site chooses one diagonal, an offset $c\ge0$ and a step $d>0$. Its value at $t$ has physical index $c+dt+2$. Fix any finite set of distinct sites, a cutoff $B$ and a count $k$. Inside **every** positive-step progression of parameters there is a positive-step subprogression with the following property. At each site, the same $k$ distinct primes above $B$ divide every term on the subprogression. Each occurs at a fixed odd exponent and is absent from every other selected site. This holds for mixed diagonals, unequal steps and arbitrary starting residues. Choosing $k\ge2$ forces simultaneous composite values. [Persistent factors](HosoyaPersistentAffineFactors.lean) · [Valuation periods](HosoyaAffineValuationPeriods.lean) · [Canonical upper sequence and prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## The common-divisor calculation

Write $\omega^2=\omega+1$ and $\operatorname{im}(x+y\omega)=y$ in $\mathbb Z[\omega]$. Attach a plus sign to the physical index on the upper diagonal and a minus sign on the lower. For two signed affine indices $r+at,s+bt$ order the sites so that $a\le b$. Their pointwise gcd divides the fixed positive integer
$$
\left|\operatorname{im}\left(\omega^{as-br}(\omega-4)^{b-a}\right)\right|.
$$
For example, $\gcd(U_{2t+3},V_{t+2})$ divides 37 at every parameter. The formula covers all four choices of diagonal. [Gcd bound](HosoyaTwoDiagonalAffineGCD.lean) · [Elimination of the parameter](HosoyaAffineZeroElimination.lean)

At a common zero modulo $q$, the two signed powers of $\omega$ represent the same class as $\omega-4$ in the group of units modulo scalar units. Raising them to the two signed slopes eliminates $t$. The resulting integral element has zero imaginary coefficient modulo $q$. Its coefficient over the integers is nonzero: when $b>a$, evaluation at the two roots $4,-3\bmod11$ makes one image zero and the other a unit. When $a=b$, distinct offsets give a nonzero Fibonacci coefficient. [Projective identity](HosoyaSignedProjectiveZeros.lean) · [Nonvanishing](HosoyaSignedObstruction.lean)

## Exceptional parameters and ordinary prime counts

Fix $m>0$. In every interval of $4\cdot2^h$ consecutive parameters there are at most $C(T,m)(h+1)$ exceptions to having a private odd-valuation prime outside $2m$ at **every** site. The constant in Lean is explicit and independent of the interval’s location. A failing site has squarefree part dividing $2m$ times the product of its pairwise gcd bounds. Each candidate square class has only logarithmically many hits in an affine sample, by the translated dyadic bound for the corresponding diagonal. This produces a good sample inside each prescribed progression. Freezing valuations and iterating produces the fixed primes in the first paragraph. [Square-class bound](HosoyaAffineSquareClasses.lean) · [Counting the exceptional parameters](HosoyaSparseAffineExceptions.lean) · [Earlier one-diagonal square-class count](SquareClassWindows.md)

At every other parameter, select a subset $P$ of the sites and prescribe any vector of quadratic signs. The ordinary density of auxiliary primes in each reduced class modulo $m$ with all those signs is $1/(2^{|P|}\varphi(m))$ among primes, or $2^{-|P|}$ within that class. The limit is taken in the auxiliary prime cutoff for the chosen parameter. The earlier moving-window theorem allows the width and modulus to grow. This affine theorem allows unbounded separations between sites and gives a logarithmic exceptional count for fixed forms and modulus. These results leave open the infinitude of primes equal to $U_i$. [Prime-sign densities](HosoyaOrdinaryAffineCharacters.lean.in) · [Moving-window theorem](MovingQuadraticCharacterPatterns.md) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

## Verification

Integer arithmetic checked the gcd formula on 153 distinct pairs of forms, at 160 parameters per pair. At $t=125$, the upper value $U_{2t+3}$ has private factors 97 and 223 and the lower value $V_{t+2}$ has private factors 31 and 137, all with exponent one. Fibonacci periods modulo their squares give the same witnesses at every $t\equiv125\bmod 99392589925440$. For $0\le t<4096$ and $m=5$, removing primes $2,5,37$ left nonsquares at both sites except at the four parameters $0,1,6,7$.

Lean 4.33.1 rebuilt 61 notebook modules and a separate audit module from frozen sources. All 62 passed independent kernel replay. All 357 axiom reports, including the 17 new theorems and `WeakPNT_AP`, used only `propext`, `Classical.choice` and `Quot.sound`. All 283 recursively compiler-resolved Formal Conjectures sources, including their umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The 15 external source files matched the pinned PrimeNumberTheoremAnd and LeanArchitect blobs. Two unrelated Fourier lemmas in the upstream Wiener file contain placeholders outside the dependency closure of the prime number theorem used here.

The live DeepMind file matched its pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Earlier notebook work supplied one divisor at each upper-diagonal affine site on a chosen reduced class and bounded joint fibres modulo powers of a fixed prime. Here either diagonal is allowed, every initial parameter progression has a suitable subprogression, and each site receives arbitrarily many persistent private factors with fixed odd valuations. The character proportions count auxiliary primes. Searches of DeepMind and Open Math Agents issues and PRs and the Left to Solve solved feed found no matching formalization. [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical source PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Earlier affine divisors](https://github.com/vincentkoc/solved-conjectures/pull/133) · [Earlier affine fibres](https://github.com/vincentkoc/solved-conjectures/pull/451) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

Run the focused arithmetic replay with `HosoyaPersistentAffineFactors`. For the ordinary auxiliary-prime limits, run the following from the notebook root in the pinned environment. The optional `--sources DIR` uses local copies of the 15 pinned external sources. [Prime-frequency replay](replay-hosoya-window-characters)

~~~sh
runner="$PWD/research/arxiv/2211.10788/replay-hosoya-window-characters"
(cd "$FC" && lake env python3 "$runner" --affine)
~~~

Codex assisted with the formalization.