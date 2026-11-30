# Fourteen certified factorial gaps

Fix a positive modulus $m$ and a unit $a\bmod m$. Among primes $p\le X$ in this class, eventually more than **98.577%** have at least seven distinct indices $j$ satisfying
\[
   (j-k)!\equiv j!\pmod p,\qquad 1\le j-k<j<p,
\]
where $k$ is a prime between 23 and 79. The seven indices may use the same length. Each attained residue has a least positive representative index. The seven upper indices lie outside those representatives, so $\{j!\bmod p:1\le j<p\}$ misses at least seven nonzero residues. The estimate uses these fourteen lengths alone. [Relative frequencies and host image](Erdos478NaturalCertifiedPoissonSchedule.lean.in) · [Canonical upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

For any increasing subschedule of these primes, write $Z_k(p)$ for the number of its upper indices at length $k$. For sufficiently large $X$ the empirical frequency of every event in the count vector $(Z_k)_k$ differs by less than $4\cdot10^{-12}$ from its probability under independent Poisson(1) variables. The same $X$ works for all events once the schedule and reduced class are fixed. For all fourteen lengths the number of distinct upper indices has the same error against Poisson(14). The relative density of seeing no such collision exists and differs from $e^{-14}$ by less than $4\cdot10^{-12}$. Taking the event that all fourteen counts are positive shows that eventually more than $0.1626\%$ of the primes in each reduced class realize every one of the fourteen lengths. Its independent probability is $(1-e^{-1})^{14}$, and $(1-1/2.71828)^{14}-4\cdot10^{-12}>0.001626$. The seven-index estimate uses the lower tail of Poisson(14). [Exact interval and membership](Erdos478CertifiedEndpointTotals.lean) · [Joint comparison used in the proof](https://github.com/vincentkoc/solved-conjectures/pull/1076)

At $p=131$ the fourteen lengths give eight colliding pairs and exactly seven upper indices, $40,59,75,76,83,99,118$. The index $83$ occurs at both gaps $71$ and $73$. Thus summing the coordinates can overcount at an individual observation prime. At $p=2521$ every one of the fourteen lengths occurs. The proof checks an explicit upper index for each length. [Checked finite example](Erdos478NaturalCertifiedPoissonSchedule.lean.in)

For every prime $23\le k\le79$ and $0\le b\le k$, the **ordinary** density, among all primes, of $Z_k(p)=b$ is exactly $\binom{k}{b}D_{k-b}/k!$, where $D_j$ counts derangements of $j$ letters. The earlier finite-pattern theorem gives a rational density for arbitrary fixed gap counts by interpolation. The formula here evaluates each marginal throughout the specified interval by grouping permutations according to their support. The general reduced-class joint comparison above is approximate. [General finite-pattern density](ExactCollisionCounts.md) · [Exact fixed-point frequencies](Erdos478ExactRencontresFrequencies.lean) · [Transfer to the factorial counts](Erdos478ExactHighGapMarginals.lean)

Cobeli and Zaharescu give a Poisson occupancy law for random mappings and conjecture that factorial residue multiplicities behave this way as the modulus grows. Here each coordinate counts pairs of factorials at a prescribed index difference, and the observations range over primes in one reduced class. [Cobeli and Zaharescu, *Factorials (mod p) and the average of modular mappings*](https://arxiv.org/abs/2011.07582)

## Arithmetic certificates

For the monic polynomial $F_k(X)=X(X-1)\cdots(X-k+1)-1$, the witnesses give $F_k=GQ$ modulo an auxiliary prime $q$, with $G,Q$ monic of degrees $k-2,2$. A Bézout identity certifies separability. In the quotient by $G$, binary powering gives $X^{q^d}=X$. Another Bézout identity makes $X^{q^d}-X$ coprime to $Q$. Thus the $d$-th power of a lifted Frobenius fixes precisely $k-2$ of the original roots. Irreducibility in prime degree and the transposition give the full symmetric action. At $k=47$ the degree of $G$ is $45$, yet $d=39$. Its irreducible factor degrees divide $39$, so this witness requires a reducible $G$. For the larger degrees, the verifier checks eight binary exponent bits at a time. The elaborator proposes intermediate coefficient vectors, and Lean checks each segment in the kernel. [Modular tests](Erdos478QuadraticOrbitIsolation.lean) · [Frobenius lift](Erdos478OddPowerGapActions.lean) · [Symmetric action in any normal splitting extension](Erdos478LargeGapSymmetricActions.lean)

| Gap $k$ | Auxiliary prime $q$ | Frobenius power $d$ |
| ---: | ---: | ---: |
| 23 | 5 | 21 |
| 29 | 37 | 27 |
| 31 | 37 | 29 |
| 37 | 5 | 35 |
| 41 | 179 | 39 |
| 43 | 467 | 41 |
| 47 | 101 | 39 |
| 53 | 263 | 45 |
| 59 | 523 | 57 |
| 61 | 17 | 59 |
| 67 | 71 | 65 |
| 71 | 79 | 69 |
| 73 | 113 | 71 |
| 79 | 479 | 77 |

Philip Weiss tabulated full symmetric actions for all odd primes below 100 for the plus-one polynomial, and Peter Mueller reported checking all primes below 5500. Reflection $X\mapsto k-1-X$ identifies its splitting field with that of the minus-one polynomial for odd $k$. The individual symmetric groups and the Frobenius factorization method have prior credit. This result supplies Lean witnesses for the specified interval and applies them to joint factorial-collision frequencies in each reduced progression. Klurman and Munsch proposed in §3 of their paper to apply Chebotarev to products of gap polynomials and count fixed points in the resulting Galois action. [Weiss and Mueller](https://mathoverflow.net/questions/514611/galois-group-of-xx-1-cdotsx-p11) · [Klurman and Munsch, §3](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Certificate coverage](Erdos478FiniteScheduleCertificates.lean)

## Verification

From the pinned Formal Conjectures Lake environment run the supplemental target.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target certified-poisson-schedule
```

Lean 4.33.1 independently kernel-replayed 493 modules across 830 internal import edges. The clean replay built 20 modules from source and reused 473 objects after checking source, dependency and object-part hashes. The closure includes 275 modules from the pinned analytic port. All twenty new objects matched the development builds byte for byte. The independent audit covered 100 new declarations and fifteen prerequisites, including residue Frobenius, the prime-degree permutation criterion, the joint count limit, the host deficit and general finite-Galois Chebotarev. Their axiom sets lie in propext, Classical.choice and Quot.sound. Sixteen typed comparisons check the canonical host and prime denominator, the interval of lengths, the numerical threshold and the simultaneous event quantifiers. Only the separately compared host statement retains its placeholder axiom. The build checked 283 host sources at the campaign pin. The prime limits use the checked finite-Galois Chebotarev and prime ideal proofs from the pinned port. Erdős 478 asks for the normalized factorial image along all primes. Its conjectured limit remains open. [Replay script](replay-natural-density) · [Pinned analytic port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750)
