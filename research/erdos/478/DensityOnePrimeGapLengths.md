# A density-one family of factorial gap lengths

For a relative natural density one of prime lengths $\ell$, the rational Galois group of
$F_\ell(X)=X(X-1)\cdots(X-\ell+1)-1$ acts transitively on ordered pairs of distinct roots.
The proof gives a sufficient arithmetic test with the same density. Both limits count
prime lengths up to $Y$ with weight one and denominator $\pi(Y)$. [Ordinary density and band theorems](Erdos478NaturalDensityOneGapBands.lean.in) · [Counting transfer](Erdos478CertifiedLengthDensity.lean)

For the factorial application, write $A_p=\{j!\bmod p:1\le j<p\}$.
For each prime observation modulus $p$, let $U_{K,H}(p)$ contain the distinct upper endpoints
$j$ for which $(j-\ell)!\equiv j!\pmod p$, $1\le j-\ell<j<p$, for some certified prime
$\ell\in(K,H]$. Fix $H(K)/K\to L>1$, $\eta>0$, and $A>(L-1)/\eta^2$.
For every sufficiently large $K$ and then every sufficiently large $X$, more than
$1-A\log K/K$ of the primes $p\le X$ satisfy both
\[
  \left|\,|U_{K,H(K)}(p)|\,\frac{\log K}{K}-(L-1)\right|<\eta,\qquad
  |A_p|+|U_{K,H(K)}(p)|\le p-1 .
\]
The threshold for $X$ may depend on $K$. With $H=2K$, each $b<1$ yields
at least $\lceil bK/\log K\rceil$ missing nonzero residues on this proportion of
primes for any $A>1/(1-b)^2$. Taking $b=9/10$ and $A=101$ gives explicit constants.
The previous fixed sieve gave band coefficient $4(L-1)/5$. The pinned Erdős 478
conjecture asks for the limit $|A_p|/p\to1-1/e$ along all primes and remains open.
An earlier one-sided exponential bound treats prime lengths congruent to 3 or 4 modulo 7 and gives the smaller dyadic threshold $\lceil K/(4\log K)\rceil$. [Two-class exponential estimate](https://github.com/vincentkoc/solved-conjectures/pull/330)

[Certified second moment](Erdos478DensityOneGapBands.lean) · [Four-fifths result](https://github.com/vincentkoc/solved-conjectures/pull/976) · [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## The prime-square test

Choose a prime $5\le q<\ell$ with $\ell\equiv1\bmod q$. Write $\ell=qm+1$
and let $a=m\bmod q$. When $a\ne0,-1$, the test asks whether
\[
 D_q(\ell)=(-1)^{\lfloor\ell/2\rfloor}\bigl(1-(1+a)^\ell\bigr)
\]
is a nonsquare in $\mathbf F_q$. For example $\ell=41$ and $q=5$ give $a=3$ and
$D_5(41)=2$, a nonsquare. The four-fifths sieve misses length 41.
[Digit test](Erdos478PrimeGapDigitObstruction.lean) · [Galois implication](Erdos478PrimeDigitConjugacy.lean)

In characteristic $q$, complete blocks of $q$ consecutive factors give
$F_\ell=X(X^q-X)^m-1$. In the product of its derivatives over the roots,
the factors corresponding to the base field have norm one. The remaining
calculation exchanges the two monic polynomial root products and evaluates
on $\beta^{q-1}=1+a$. The exponent $m+1$ is coprime to $q-1$, because it is
congruent to $\ell$ modulo $q-1$. The resulting unsigned product is
$1-(1+a)^{m+1}=1-(1+a)^\ell$. The Vandermonde sign gives the displayed $D_q(\ell)$.
A nonsquare supplies a square root moved by the $\ell$th power of Frobenius.
Frobenius fixes no root of $F_\ell$ in the prime field. Its lift is therefore a
derangement whose order does not divide $\ell$. This excludes the affine
alternative in Burnside’s theorem for groups of prime degree.
[Complete blocks](Erdos478PrimeCharacteristicBlocks.lean) · [Derivative norm](Erdos478PrimeCriticalNorm.lean) · [Frobenius](Erdos478GapNonsquareFrobenius.lean) · [Müller’s prime-degree proof](https://arxiv.org/abs/math/0310200)

## Why the certified primes have density one

Use the nested moduli $M_n=(n!)^2$. At a new prime $q=n+1\ge5$, the preceding
modulus contains both $4$ and $q-1$ as divisors, and is coprime to $q^2$.
Each old unit fixes the sign and a positive exponent coprime to $q-1$.
The map $a\mapsto(1+a)^\ell$ permutes the field. At least $(q-3)/2$ of the
digits $a\ne0,-1$ give a nonsquare signed value. Each gives a distinct unit
$1+qa\bmod q^2$. Thus every surviving old class loses at least a $1/(4q)$
fraction of its lifts. At composite steps all old classes lift with equal
multiplicity. The accumulated loss diverges by the divergence of the reciprocal
prime sum. For every $\varepsilon>0$ a single finite union of reduced classes
therefore certifies a fraction exceeding $1-\varepsilon$. The prime number theorem
for each fixed union, followed by the ordinary prime-count transfer, gives the
density without any uniform estimate in a growing modulus.
[Digit census](Erdos478PrimeDigitSliceCount.lean) · [CRT contraction](Erdos478PrimeSieveRefinement.lean) · [Finite iteration](Erdos478PrimeSieveIteration.lean) · [Finite certificates](Erdos478PrimeSieveAdmissibility.lean)

Each certified prime length has second root-count moment two. The notebook’s
distinct-prime covariance and degree-one prime ideal theorem then give the displayed
concentration for the union of certified endpoints. Klurman and Munsch use the
same factorial-gap polynomial up to translation, irreducibility and degree-one
prime ideals to estimate missing factorial residues. The additional ingredients
here are the variable-prime discriminant criterion, its diverging sieve, and the
full band coefficient for certified endpoints. The checked analytic input uses
the pinned Tau Ceti port and the previously replayed fixed-class von Mangoldt theorem.
[Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Endpoint variance](Erdos478ProportionalEndpointLaw.lean) · [Pinned analytic source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)

The DeepMind issue and formalization give the host question. The inspected Open
Math Agents reduction and its complement-counting proof concern the equivalence
between image density and omitted-residue density. The checked host, notebook and
literature searches located no matching density-one prime-length sieve.
[DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Formalization](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Complement-counting proof](https://github.com/lefttosolve2/open-math-agents/pull/90980)

Lean 4.33.1 independently kernel-replayed 301 modules across 445 internal import edges. The clean replay built 25 modules from source and reused 276 objects after checking source, dependency and object-part hashes. The closure includes 197 modules from the pinned analytic port. All 25 new objects matched the strict development builds byte for byte. The axiom audit checked 105 new public declarations and 14 prerequisites. One new declaration is axiom-free. The others use only propext, Classical.choice and Quot.sound. Thirteen typed fixtures check the canonical interval and prime filter, the new certificate at 41, the digit census, the factorial-modulus iteration, the finite density approximation, rational pair transitivity, unweighted and weighted prime limits, membership, both window thresholds and the dyadic constant. The host declaration retains its existing placeholder axiom. The build checked 283 host sources at the original campaign pin.

From the pinned Formal Conjectures Lake environment, set `notebook` to the checkout and run

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target density-one-gap-bands
```
