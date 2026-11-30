# Factorial collisions after deleting whole gap lengths

Fix $0<A<1/2304$ and take $K$ sufficiently large. Let $T_K$ be all prime lengths in $(K,2K]$, and let $S_K\subseteq T_K$ be the lengths that pass the digit test. Both cardinalities are asymptotic to $K/\log K$. Choose any finite modulus bound $M$, then take $X$ sufficiently large in terms of $A,K,M$. In every reduced class $a\bmod m$ with $1\le m\le M$, more than $1-\exp(-AK/\log K)$ of the primes $p\le X$ satisfy the following simultaneous statement. Inspect **all** collisions and delete any set of at most $|T_K|/4$ prime lengths. Among the remaining lengths in $S_K$ there are still at least $\lceil K/(3\log K)\rceil$ distinct upper endpoints $j$ with
\[
 (j-\ell)!\equiv j!\pmod p,\qquad 1\le j-\ell<j<p .
\]
The canonical factorial image on $1,\ldots,p-1$ misses at least this many nonzero residues. The observer may choose a different deletion set for every prime. The budget counts every prime length in the band. The formal quantifier allows any finite set of prime lengths within that budget, even if it includes lengths outside $T_K$. The denominator of the exceptional fraction counts only primes in the chosen residue class. [Quarter-deletion theorem](Erdos478NaturalTrimmedProgressions.lean.in) · [Endpoint and factorial-image certificates](Erdos478TrimmedBandWitnesses.lean)

## Deletion fraction and surviving deficit

For positive integers $s$, write
\[
  F_s(\rho)=1-\frac1{2s}-\frac{s+1}{2}\rho .
\]
After deleting at most a fraction $\rho$ of the certified band, every $b<F_s(\rho)$ gives at least $\lceil bK/\log K\rceil$ surviving endpoints with the same exponential estimate for every $0<A<(F_s(\rho)-b)^2/4$. At $\rho=1/4$, taking $s=2$ gives $F_2(1/4)=3/8$. Choosing $b=1/3$ leaves a margin of $1/24$, so the admissible exponent is $A<(1/24)^2/4=1/2304$. Every fixed $0\le\rho<1/2$ therefore admits a positive deficit coefficient. A second statement uses a deletion budget $\rho K/\log K$. More generally, if $H(K)/K\to L>1$ and the deletion budget multiplied by $\log K/K$ tends to $\rho$, put $c=L-1$. For $b+(s+1)\rho/2<c(1-1/(2s))$, the exponent can be any
\[
  0<A<\frac c4\left(1-\frac1{2s}-\frac{b+(s+1)\rho/2}{c}\right)^2.
\]
The checked prime number theorem gives $|T_K|\log K/K\to1$. Taking the varying budget to be $|T_K|/4$ gives the full-band quarter bound. The $K$ threshold is uniform in the progression. The later threshold in $X$ can depend on $K,M$ and the fixed parameters. [Proportional bands with varying budgets](Erdos478NaturalTrimmedCollisionBands.lean.in) · [Simultaneous class bounds](Erdos478NaturalTrimmedProgressions.lean.in)

Membership in $S_K$ depends only on the length. A prime length $\ell$ qualifies if some prime $5\le q<\ell$ passes the finite digit test for the gap polynomial. The test ensures double transitivity on its roots. [Certification predicate](Erdos478PrimeSieveSoundness.lean) · [Digit test](Erdos478PrimeDigitConjugacy.lean)

The fixed-root count $Z$ on each relevant Galois coset has first two moments $1$ and $2$. For $t=(s+1)/2$ the integer inequality $(Z-s)(Z-s-1)\ge0$ gives
\[
  \min(Z,t)\ \ge\ Z-\frac{Z(Z-1)}{2s}.
\]
Hence clipping at $t$ retains mean at least $1-1/(2s)$, and deleting a whole length loses at most $t$ in the clipped sum. The estimate $e^{-x}\le1-x+x^2/2$ and the second-moment bound yield a lower-tail exponent $(1-1/(2s)-a)^2/4$ at clipped-average threshold $a$. Averaging successively over the subgroup fixing the earlier roots and the observed solvable quotient multiplies the Laplace bounds. The joint cyclotomic Frobenius law transfers the result to ordinary prime counts. Distinct retained lengths have disjoint endpoint sets beyond a finite cutoff for each fixed band. [Clipping inequality](Erdos478TrimmedMomentFrontier.lean) · [Coset induction](Erdos478ClippedRootProducts.lean) · [Relative prime law](Erdos478RelativeClippedRows.lean.in) · [Earlier unconditional class law](https://github.com/vincentkoc/solved-conjectures/pull/1049)

For $0<\rho\le1/2$, some $s\ge2$ has $1\le s(s+1)\rho$ and $s(s-1)\rho\le1$. This $s$ maximizes $F_s(\rho)$. A four-atom probability law on $0,1,s,s+1$ has the required two moments. After removing exactly mass $\rho$, its surviving first moment equals $F_s(\rho)$. Removing half the mass of the law supported on $0,2$ can leave zero. These examples prove sharpness for the two-moment optimization. The arithmetic density and its exponential rate have only the bounds proved here. [Extremal laws and optimal cutoff](Erdos478ExtremalTrimmingLaws.lean)

Klurman and Munsch studied missing factorial residues through prime ideals of consecutive-product polynomials. In §3 they proposed applying Chebotarev to products of gap polynomials and counting fixed points of the joint Galois action. The notebook has previously controlled fixed numbers of erased lengths, deletions of intervals of factorial indices, and sums over an entire prime band. The present theorem deletes a positive proportion of the band, simultaneously over all data-dependent choices. The full host limit for the factorial image divided by $p$ remains open. Historical priority for this trimming bound is unestablished. [Klurman and Munsch, §3](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Nearest-return spectrum](NearestReturnSpectrum.md) · [Pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750)

## Verification

From the pinned Formal Conjectures Lake environment run the notebook's replay script.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target trimmed-bands
```

Lean 4.33.1 independently kernel-replayed 438 modules across 734 internal import edges. The clean replay built 8 modules from source and reused 430 objects after checking source, dependency and object-part hashes. The closure includes 275 modules from the pinned analytic port. All eight new notebook objects matched the strict development builds byte for byte. The audit checked 32 new declarations and 14 prerequisites, including the general finite-Galois Chebotarev density theorem and the conditional fixed-root moments. Each uses only propext, Classical.choice and Quot.sound. Eleven typed comparisons cover the original host limit and interval, the relative prime denominator, the deletion budgets for the certified lengths and for all prime lengths, all deletion fractions below one half, exact versus asymptotic deletion budgets, and the sharp two-moment frontier. The host declaration retains its existing placeholder axiom. The build checked 283 host sources at the original campaign pin. [Replay script](replay-natural-density) · [Pinned analytic port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)
