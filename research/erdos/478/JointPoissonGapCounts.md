# Joint Poisson laws for factorial-gap counts

Fix a strictly increasing finite list of prime lengths $k_1,\ldots,k_T$. For each prime $p$, count at length $k_i$ the upper indices of factorial collisions in $[1,p)$. Assume $k_i\ge5$ and the Galois group of the corresponding consecutive-product polynomial acts on its roots as the full alternating or symmetric group. For any reduced class $a\bmod m$, the relative empirical law of this count vector approaches the product of $T$ Poisson(1) laws with the following error. For $r+3\le\min_i k_i$ and every $\varepsilon>0$, all sufficiently large $X$ satisfy, simultaneously for every $E\subseteq\mathbb N^T$,
\[
 \left|\Pr_{p\le X,\,p\equiv a\bmod m}(Z(p)\in E)
       -\Pr((Y_1,\ldots,Y_T)\in E)\right|
 < e^2(2^r+1)/r!+\varepsilon,
\]
where the $Y_i$ are independent Poisson(1) variables. The prime cutoff can depend on the schedule, $m$, $a$ and $\varepsilon$. The error is independent of $T$. For schedules starting at 23 the eventual error is strictly below $4\cdot10^{-12}$. [Joint progression law](Erdos478ProgressionCountVectors.lean.in) · [Quantifiers and numerical bound](Erdos478NaturalJointPoissonCounts.lean.in)

## Distinct indices and the factorial image

Beyond finitely many primes, upper endpoints from different chosen lengths are distinct. Their union therefore has a relative empirical law within the same error of a Poisson variable of mean $T$. For all thresholds $D$ at once, the proportion of primes missing at least $D$ nonzero factorial residues exceeds $\Pr(\mathrm{Poisson}(T)\ge D)-e^2(2^r+1)/r!-\varepsilon$. This compares directly with the image of $j\mapsto j!\bmod p$ on the canonical interval $1\le j<p$. The normalized image limit in the host statement remains open. [Endpoint transfer](Erdos478JointEndpointFrequencies.lean) · [Poisson sum](Erdos478PoissonEndpointTotals.lean) · [Pinned host statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Dependence between splitting fields

The Galois action need not be a direct product. After fixing all earlier roots, the image at a larger full-action prime length contains the alternating group. Intersecting with the kernel of a solvable quotient still contains that perfect subgroup in its image. This removes the extra root-movement hypothesis in the earlier single-atom estimate. On each remaining coset, exact binomial moments control every bounded function of the current count. Replacing the coordinates successively and summing the factorial error over distinct lengths gives the stated horizon-independent estimate. Finite support of the observed counts upgrades convergence for each event to one cutoff for all events. [Perfect subgroup lemma](Erdos478PerfectRootKernels.lean) · [Replacement of coordinates](Erdos478PrefixLawReplacement.lean) · [Uniformity over events](Erdos478FiniteSupportTestLimits.lean) · [Earlier single-atom estimate](https://github.com/vincentkoc/solved-conjectures/pull/1068)

The joint estimate for a specified schedule assumes the stated root actions. The separate assertion that there is a relative-density-one set of usable prime lengths uses the explicit classification hypothesis in the earlier proof. Jones supplies the external group-theoretic classification. The pinned general finite-Galois Chebotarev proof supplies the ordinary prime-counting limits in Lean. Classical permutation fixed-point laws and the use of Galois fixed points for factorial residues predate this calculation. [Jones](https://arxiv.org/abs/1209.5169) · [Diaconis, Fulman and Guralnick](https://jl.baril.u-bourgogne.fr/diaconis.pdf) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Host issue](https://github.com/google-deepmind/formal-conjectures/issues/750)

## Verification

From the pinned Formal Conjectures Lake environment run the supplemental target.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target joint-poisson-counts
```

Lean 4.33.1 independently kernel-replayed 473 modules across 792 internal import edges. The clean replay built 15 modules from source and reused 458 objects after checking source, dependency and object-part hashes. The closure includes 275 modules from the pinned analytic port. All fifteen new objects matched the development builds byte for byte. The independent audit covered 58 new declarations and 18 prerequisites, including the perfect-image transfer, the uniform event cutoff, the arithmetic conditioning and the pinned finite-Galois Chebotarev inputs. Their axiom sets are contained in propext, Classical.choice and Quot.sound. Twelve typed comparisons check the canonical interval, the joint count vector, the distinct endpoint law, the host deficit, the numerical cutoff and the exact classification dependency. Only the separately compared host statement retains its placeholder axiom. The build checked 283 host sources at the campaign pin. [Replay script](replay-natural-density) · [Pinned analytic port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)
