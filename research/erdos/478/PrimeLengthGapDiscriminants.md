# Four fifths of prime gap lengths in factorial collisions

Let $A_p=\{n!\bmod p:1\le n<p\}$. For all sufficiently large $K$, and then for all sufficiently large $X$ depending on $K$, more than $1-321\log K/K$ of the primes $p\le X$ satisfy
$$
  |A_p|+\left\lceil\frac{3K}{4\log K}\right\rceil\le p-1.
$$
The same primes have at least $\lceil 3K/(4\log K)\rceil$ distinct indices $j<p$ for which $j!\equiv(j-\ell)!\pmod p$, with $j-\ell\ge1$ and some prime $K<\ell\le2K$ in the family below. Each $j$ is counted once, even when several lengths work. [Ordinary-prime theorem](Erdos478NaturalFourFifthsBands.lean.in) · [Endpoint definition](Erdos478FactorialEndpointCounts.lean)

More generally, suppose $H(K)/K\to L>1$. Let $U_p(K,H)$ be the set of these upper endpoints for the selected prime lengths in $(K,H(K)]$. Write $c=4(L-1)/5$. For every $\eta>0$ and $A>c/\eta^2$, for all sufficiently large $K$ and then sufficiently large $X$, a proportion greater than $1-A\log K/K$ of primes $p\le X$ satisfy both
$$
  \left|\frac{|U_p(K,H)|\log K}{K}-c\right|<\eta,\qquad
  |A_p|+|U_p(K,H)|\le p-1.
$$
Taking $L=2$, $\eta=1/20$ and $A=321$ gives the first statement. Taking $\eta=2/15$ instead gives at least $\lceil2K/(3\log K)\rceil$ missing nonzero residues for a proportion greater than $1-46\log K/K$, since $(4/5)/(2/15)^2=45$. At the same dyadic window the earlier theorem gives $\lceil K/(4\log K)\rceil$ with exceptional proportion less than $49\log K/K$. The threshold for $X$ can depend on $K$. The canonical limit $|A_p|/p\to1-1/e$ along all primes remains open. [Concentration](Erdos478FourFifthsLengths.lean) · [Earlier dyadic estimate](Erdos478NaturalFrobeniusBands.lean.in) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Which gap lengths qualify?

For primes $\ell>5$, the local tests certify double transitivity of the rational Galois action on the roots of $f_\ell(X)=X(X-1)\cdots(X-\ell+1)-1$ whenever any row holds.

| Modulus | Residues of $\ell$ | Witness |
| --- | --- | --- |
| 36 | 7, 13, 17, 19, 23, 29 | Signed derivative product in characteristic three |
| 7 | 3, 4 | Previously checked binary cubic |
| 15 | 2, 13 | Binary factor dividing $X^{16}-X$ |
| 31 | 4, 5, 8, 23, 26, 27 | Binary factor dividing $X^{32}-X$ |

For the analytic family, the length must also be coprime to 39,060. This omits the finitely many prime divisors of the modulus. The prime 19 qualifies through the ternary test alone, while 37 misses all four rows. The union covers 6,912 of the 8,640 reduced residue classes modulo 39,060. To count it, use the coordinates modulo 180, 7 and 31. They have 48, 6 and 30 units respectively. Exactly $18\cdot4\cdot24$ unit triples miss every test. The older mod-7 test alone gives one third of the prime lengths. The theorem gives a sufficient family, leaving the Galois actions outside it open. [CRT count](Erdos478PrimeLengthResidueWeight.lean) · [Equivalence with the local tests](Erdos478PrimeLengthClassBridge.lean) · [Earlier one-third theorem](https://github.com/vincentkoc/solved-conjectures/pull/303)

## Why the local tests work

In characteristic three, put $h(Y)=Y^3-Y$ and write $\ell=3n+r$. For $r=1$ take $Y=X$. For $r=2$ take $Y=X+1$. The two gap polynomials become $Yh(Y)^n-1$ and $(Y^2-1)h(Y)^n-1$. Each is $-1$ at $0,1,-1$. After these linear factors are removed from the product of the derivatives at all roots, the remaining quadratic contributes $-1$ precisely when $n\equiv1\pmod3$. One can evaluate the quadratic product after adjoining $i$ with $i^2=-1$ and descend the result. Accounting for the sign from the degree and the derivative of the second polynomial gives signed product $-1$ at the six residues modulo 36. The signed product is a Vandermonde square in every splitting field, including in the proof where roots are counted with multiplicity. Thus these splitting fields contain $i$, whose cubing orbit has period two. [Block identities](Erdos478TernaryGapBlocks.lean) · [Slope products](Erdos478CenteredGapSlopes.lean) · [Square identity](Erdos478SplitSlopeSquare.lean) · [Splitting-field conclusion](Erdos478TernaryGapSplitting.lean)

In characteristic two, write $\ell=2m+1$. The gap polynomial becomes $X(X(X+1))^m-1$. Explicit common polynomial divisors with $X^{2^d}-X$ produce a nonfixed point of Frobenius whose period divides $d$, for $d=4$ or $5$. For example, $X^4+X^3+1$ certifies $m\equiv8\pmod{15}$. The witness and quotient identities are checked in the polynomial ring. For $\ell>5$ each such period is coprime to $\ell$. [Eight binary certificates](Erdos478BinaryGapCertificates.lean) · [Period argument](Erdos478BinaryResiduePeriods.lean)

At an auxiliary prime $q\le\ell$ the gap polynomial has no root in the prime field. A lift of residue Frobenius therefore fixes no gap root. The local witness shows its $\ell$th power is nontrivial. Such a derangement excludes the affine alternative in Burnside’s prime-degree theorem, so the rational Galois action is transitive on ordered pairs of distinct roots. The second root-count moment is then two. The notebook’s prime-ideal variance estimate and the prime-class asymptotic give the ordinary-prime endpoint bound above. The supplemental Lean adapter discharges both analytic hypotheses using the pinned degree-one prime ideal theorem and the checked arithmetic-progression prime count. [Frobenius lift](Erdos478OddPrimeFrobeniusObstruction.lean) · [Prime-degree implication](Erdos478PrimeLengthConjugacy.lean) · [Ordinary prime counts](Erdos478NaturalProportionalCollisions.lean.in) · [Analytic source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)

Klurman and Munsch use factorial-gap polynomials and degree-one prime ideals to study missing factorial residues. The prime-degree group argument follows Burnside’s theorem in the form proved by Müller. The present contribution is the characteristic-three calculation, the additional binary witnesses and their combined four-fifths concentration result. The Open Math Agents reduction and its solved complement-counting step concern the passage between the full image and omitted-residue proportions. [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Müller](https://arxiv.org/abs/math/0310200) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Host formalization](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Complement-counting proof](https://github.com/lefttosolve2/open-math-agents/pull/90980)

Lean 4.33.1 independently kernel-replayed 276 modules across 404 internal import edges. The clean replay built 33 modules from source and reused 243 objects after checking source, dependency and object-part hashes. The closure includes 197 modules from the pinned analytic port. All 21 new objects matched the strict development builds byte for byte. The axiom audit checked 80 new public declarations and nine prerequisites. Five new declarations are axiom-free. The others rely only on standard axioms. Nine typed examples compare the canonical host interval and prime filter, the residue census and exclusions, splitting-field and rational-action implications, band membership and mass, the two thresholds in the general concentration theorem, and the explicit dyadic prime fraction. The host declaration retains its existing placeholder axiom. The build checked 283 host sources at the original campaign pin.

From the pinned Formal Conjectures Lake environment, set `notebook` to the checkout and run

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target four-fifths-bands
```
