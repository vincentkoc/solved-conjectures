# Consecutive hit and miss runs of factorial gap lengths

Fix an increasing schedule of \(T\) certified prime lengths, all greater than two. A length \(k\) is a **hit** at the observation prime \(p\) if some \(k+1\le j<p\) satisfies \((j-k)!\equiv j!\pmod p\). Otherwise it is a miss. Consecutive positions refer to the order of the chosen lengths. Different hits may occur at different factorial indices. Fix a positive modulus and a reduced class. The denominator for each ordinary relative frequency counts the primes through \(X\) in that class. [Canonical interval and endpoint witnesses](Erdos478RunEndpointWitnesses.lean) · [Pinned host question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

For positive integers \(r,s\), the relative density of the following simultaneous event exists.

* Some \(r\) consecutive scheduled lengths are all hits. Their union contains at least \(r\) distinct upper factorial indices. The factorial image on \([1,p)\) consequently misses at least \(r\) nonzero residues.
* Every \(s\) consecutive scheduled lengths contain a hit.

The density is at least
\[
1-(1-2^{-r})^{\lfloor T/r\rfloor}-\max(T+1-s,0)\,2^{-s}.
\]
For any 4,096 such lengths, eventually more than **97.42%** of primes in each reduced class have a hit run of seven with seven distinct upper endpoints and have no miss run of eighteen. The individual two tails can be bounded separately. The finite estimates allow dependencies in the Galois actions. [Finite class law](Erdos478PrimeClassCollisionRuns.lean.in) · [Density with distinct endpoint witnesses](Erdos478CollisionRunsWithDeficit.lean.in) · [Numerical bound](Erdos478NaturalCollisionRuns.lean.in)

## Growing dyadic bands

Order the prime lengths \(K<k\le2K\) that pass the notebook's digit test. Their number \(T\) satisfies \(T\sim K/\log K\). Write \(n=\lfloor\log_2 T\rfloor\) and \(u=\lceil\log_2(n+1)\rceil\). For sufficiently large \(K\), take \(r=n-2u\), \(s=n+u+1\). The exceptional relative density is at most \(\exp(-(n+1))+1/(n+1)\). For every finite modulus bound \(M\), once \(X\) is sufficiently large in terms of \(K,M\), the observed exceptional proportion is less than \(3/(n+1)\) simultaneously in every reduced class of every \(m\le M\). Thus, with relative probability tending to one in this order, there is a consecutive hit run of length \(\log_2 T-O(\log\log T)\), and every block of \(\log_2 T+O(\log\log T)\) certified lengths contains a hit. The proof gives one-sided bounds for the two run lengths. [Explicit rounding and error](Erdos478LogarithmicRunBounds.lean) · [Dyadic limit and simultaneous classes](Erdos478DyadicCollisionRuns.lean.in) · [Density-one digit test](DensityOnePrimeGapLengths.md)

## Proof and attribution

After fixing all earlier count data and the cyclotomic observation, the next certified action is doubly transitive on its root set in the relevant kernel. Its first and second coset moments are 1 and 2, so the conditional hit probability is at least one half. This holds for every nonnegative weighting by the solvable observation. Inductively, an aligned \(r\)-block has conditional all-hit probability at least \(2^{-r}\), even after earlier aligned blocks have failed. Splitting into \(\lfloor T/r\rfloor\) disjoint blocks bounds the first tail. For a miss block the conditional bound is at most \(2^{-s}\) at each start, and summing over all starts bounds the second tail. The finite-Galois Chebotarev theorem supplies the ordinary prime-class limits. Distinct lengths give disjoint upper endpoint sets outside a finite exceptional set for each fixed schedule. [Conditional kernel](Erdos478ConditionalCollisionRuns.lean) · [Run tails](Erdos478CollisionRunTails.lean) · [Checked Chebotarev source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)

Logarithmic longest-run laws for independent Bernoulli trials are classical. Earlier notebook work gave fair-coin domination over all observation primes for a restricted set of lengths, and estimates for deleting whole lengths after observing all counts. Here the events concern consecutive positions of the density-one certified schedule, including the two simultaneous run tests in each reduced prime class. The general normalized factorial-image limit in Erdős 478 remains open. Historical priority for this factorial run formulation is unestablished. [Schilling on independent runs](https://www.csun.edu/~hcmth031/tlroh.pdf) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Earlier hit-set law](Erdos478HitSetDensities.lean) · [Earlier deletion result](TrimmedCollisionBands.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750)

## Replay

From the pinned Formal Conjectures Lake environment run the supplemental target.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target collision-run-windows
```

The independent exact-name kernel replay checked all 449 modules and 751 import edges, including 275 external modules. All 11 new objects match their strict development builds byte for byte. The audit covered every one of the 54 new declarations, 13 prerequisites and 16 scope comparisons. Ten new declarations are axiom-free, and the others use only `propext`, `Classical.choice` and `Quot.sound`. The separately compared host conjecture retains its existing `sorryAx`. [Replay script](replay-natural-density) · [Pinned analytic port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)
