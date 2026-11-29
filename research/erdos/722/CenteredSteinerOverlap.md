# Centered variance for Steiner refinement overlaps

Let \(d\ge32,\ q=4^d,\ v=q^2+1,\ k=\lfloor\log_2d\rfloor-4\), and choose \(1\le a\le k\). Define
\[
 h=\lfloor\log_2(ad)\rfloor,\quad
 \varepsilon=\frac{16384ad}{hq},\quad
 C=\binom{q-2}{2},\quad B=\binom v3/10 .
\]
There is a common carrier design \(A=S(3,q+1,v)\) and a family of at least \(2^{16adq^2}\) labelled \(S(3,5,v)\). For every distinct ordered pair \(H,K\) and every carrier-preserving permutation \(g\),
\[
 (1-\varepsilon)B/C < |H\cap gK| < \frac ak\frac{4096d}{q^2}B .
\]
The intersection is nonempty. The upper bound holds for every point permutation. At least one pair has \(|H\cap K|>B/C\) in its original labelling. All these statements concern the same family. [Canonical family](Erdos722CanonicalCenteredOverlap.lean)

For arbitrary \(g\), put \(U=\bigcup_{P\in A}\binom P5\). The lower bound becomes \(|H\cap gK|>|U\cap gK|/C-\varepsilon B/C\). The earlier notebook family gave the same conclusions with error \(32\sqrt{ad/q}\). The new error is at most \(16384d/q\) uniformly over the permitted family sizes. Its ratio to the earlier error is at most \(512\sqrt{d/q}\), tending to zero. At fixed \(a\) it is \(O(ad/(q\log(ad)))\). [Uniform comparison](Erdos722UniformCenteredError.lean) · [Previous every-pair bound](https://github.com/vincentkoc/solved-conjectures/pull/717)

## Counting the partial target first

Let \(D=S(t,b,m)\), with \(t\le b\le m\), and let \(T\) be a family of \(b\)-sets with at most one member through any \(t\)-set. Write \(Z=|gD\cap T|\) for uniform \(g\) on the \(m\) points, \(C_0=\binom{m-t}{b-t}\), \(P_0=\binom{m-b-t}{b-t}>0\), and \(\mu=|T|/C_0\). The checked variance bound is
\[
 \operatorname{Var}(Z)\le
 \mu\bigl[1+|T|(1/P_0-1/C_0)\bigr].
\]
Inverting \(g\) gives the same overlap with source \(T\) and target \(D\). Two distinct blocks of \(T\) share fewer than \(t\) points. Conditional on the first hit, counting the still available \(t\)-subsets bounds a second hit by \(1/P_0\). Summing over the possible second blocks now costs \(|T|\). Subtracting \(\mu^2\) leaves the difference of the two reciprocal inclusion bounds. This works for incomplete and empty targets. [Permutation inversion](Erdos722InverseOverlapDistribution.lean) · [Partial-pair count](Erdos722PartialPairExposure.lean) · [Reflected second moment](Erdos722ReflectedSteinerMoment.lean) · [Centered variance](Erdos722CenteredTargetVariance.lean)

For \(t=3,\ b=5,\ m=q+1,\ q\ge64\), let \(A_0=(q^3-q)/60\) be the number of local design blocks. Counting triples gives \(|T|\le A_0\). Here \(C_0=\binom{q-2}2,\ P_0=\binom{q-7}2\), and \(A_0(1/P_0-1/C_0)\le1\). Thus every carrier has variance at most \(2\mu\), with \(\mu\le q\). [Partial capacity](Erdos722PartialTargetCapacity.lean) · [Quadratic constants](Erdos722QuadraticVarianceCalibration.lean)

## From local variance to the whole family

For \(x\le u,\ u\ge0\), use \(e^x\le1+x+e^u x^2\). On each carrier set \(x=s(\mu-Z)\), so the linear term averages to zero and the second term uses the local variance. At \(s=h/(8q)\) the upper bound on \(x\) is \(u=h/8\). Independent carrier permutations factor the exponential moment. The cost of increasing the tilt is controlled by \(h^2 e^{h/8}\le64\,2^h\le64ad\). [Centered product inequality](Erdos722CenteredPermutationTail.lean) · [Supported targets](Erdos722CarrierVarianceTail.lean) · [Logarithmic tilt](Erdos722LogarithmicVarianceTilt.lean)

For any fixed partial target with at most one block through each triple, the fraction of refinements having overlap at most its supported mean minus \(\varepsilon B/C\) is at most \(e^{-24adq^2}\). This estimate also holds for the model with arbitrary integer \(q\ge64,\ d\ge2,\ a\ge1\) whenever the required carrier and local designs exist. In the field tower the exponent pays for all point permutations and the desired family size. Directed selection enforces the estimate in both orders. [Quadratic lower tail](Erdos722QuadraticCenteredDeviation.lean) · [Family selection](Erdos722CenteredOverlapPacking.lean)

## Scope and checks

The host asks for eventual existence at every admissible order and for every fixed \(1\le r<k\). The infinite sequence here has strength three and block size five. Keevash proved the general existence theorem. Witt's spherical geometry supplies the design model, and Gilbert's packing argument underlies the family selection. Mendelsohn counts block intersection numbers in Steiner systems. Bollobás and Scott study hypergraph intersection under vertex permutations. Historical priority for the quantitative error estimate here is unestablished. [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Spherical geometries](https://doi.org/10.1007/s10623-026-01888-w) · [Gilbert](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x) · [Mendelsohn](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DE878868DEAB0C05C5D2FD1829E4A656/S0008414X00047775a.pdf/a-theorem-on-steiner-systems.pdf) · [Bollobás and Scott](https://arxiv.org/abs/1408.6348)

The live DeepMind, Left to Solve and Open Math Agents checks covered the parent statement, existence and admissibility reductions, and related overlap bounds. [Host formalization](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Large systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Automorphism issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Left to Solve](https://www.lefttosolve.com/api/solved) · [OMA parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505)

An independent calculation enumerated the 645,120 overlaps obtained from all Fano plane permutations and all subsets of its seven target blocks. It agreed with the exact second moment obtained by classifying ordered block pairs by intersection size. A separate finite-field construction produced all 68 local blocks at \(q=16\) and all 4,368 at \(q=64\), verifying all 680 and 43,680 triples respectively. In 55 of 57 targets at each order the reflected estimate was strictly smaller than the earlier second-moment estimate after centering. The \(q=64\) tests all satisfied \(\operatorname{Var}(Z)\le2\mu\).

From the pinned Lean 4.33.1 checkout with `NOTEBOOK` pointing at this notebook, run

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722CanonicalCenteredOverlap
```

With Lean 4.33.1, the clean replay rebuilt 79 notebook modules and checked each object by its exact module name. All 13 new objects matched the strict development build byte for byte. The audit covered 30 new public declarations, five earlier declarations and 12 typed comparisons of the parent, parameters, partial-target hypothesis, support, size and error. The new declarations use only `propext`, `Classical.choice` and `Quot.sound`. Four host modules were separately rebuilt from the pinned source and kernel-checked. The host question alone retained its existing `sorryAx` in the comparison audit.
