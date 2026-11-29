# Two growth constants for full point subgroups of Steiner quadruple fillings

Fix a maximal path filling on \(4\cdot 2^d\) labelled points, \(d\ge3\). Count the subgroups of its point automorphism group which contain every uniform fibre translation and occur as the **full** point group of another four-fibre filling. Each subgroup counts once. Write \(N_d\) for this count. The choice of maximal filling may change with \(d\). The preceding census gives \(N_3=1090\), \(N_4=56725\) and an exact finite formula in all dimensions. [Counted groups](Erdos722LabelledGroupCoordinates.lean) · [Finite census](SteinerLabelledSubgroupCensus.md)

**There are two distinct leading constants.** Along \(d\equiv e\bmod 2\),
\[
   N_d/2^{3d^2/4}\longrightarrow Z_e,\qquad 0<Z_1<25.29<Z_0.
\]
In particular the normalized count oscillates even if the maximal filling is chosen anew at every dimension. The constants are explicit convergent series. Independent summation through 18 in each coordinate gives approximately \(25.29873\) in even dimensions and \(25.26684\) in odd dimensions. Lean proves the strict separation at \(25.29\). [Asymptotic count](Erdos722LabelledSubgroupLimits.lean) · [Separation](Erdos722SteinerParityConstants.lean) · [Oscillation](Erdos722SteinerSubgroupOscillation.lean)

## The profile of a uniformly chosen subgroup

The three direction spaces inside \(\mathbb F_2^d\) have a common pairwise intersection of dimension \(k\). Let \(t\) be the codimension of their sum. In the quotient by the intersection, let \(a,b,c\) be their dimensions, and let \(h\) be the dimension of the kernel of the sum map from their direct sum. Put \(u=a-h,\ v=b-h,\ w=c-h\). These six nonnegative integers satisfy \(d=k+t+u+v+w+2h\). Every feasible tuple occurs. The proof provides a filling satisfying the canonical predicate \(\mathrm{IsBlockDesign}\ 3\ 4\) and attaining the least number of base-block edits for its full point group. [Feasible coordinates](Erdos722FeasibleSubgroupProfiles.lean) · [Minimum-edit realization](Erdos722SteinerProfileConstructions.lean)

Write \(\phi_0=1\), \(\phi_m=\prod_{i=1}^m(1-2^{-i})\), and
\[
 Q(u,v,w)=u^2+v^2+w^2+(u-v)^2+(u-w)^2+(v-w)^2.
\]
In the limiting distribution, \(k=t=0\) with probability one. For \(u+v+w\equiv e\bmod 2\), the probability of \((0,0,u,v,w)\) is
\[
   \frac{2^{-Q(u,v,w)/4}}{Z_e\,\phi_u\phi_v\phi_w}.
\]
It is zero for the other parity. Summing the numerator divided by the three \(\phi\) factors gives \(Z_e\). The actual uniform distribution converges in total variation, so the error tends to zero uniformly over all profile events. Exchanging \(k\) and \(t\) preserves the number of literal groups in each stratum. In dimension four, for example, the strata \((k,t,u,v,w,h)=(1,0,1,0,0,1)\) and \((0,1,1,0,0,1)\) each contain 1,260 groups. Their indices are 64 and 16, respectively. Both require three edits. [Exact symmetry](Erdos722SteinerIntersectionSymmetry.lean) · [Finite group probabilities](Erdos722LabelledSubgroupMass.lean) · [Total variation](Erdos722SteinerSubgroupParityLaw.lean)

The group index and minimum edit count have a joint law as well. Write the relative index as \(2^r\) and the least edit count as \(m\). For \(d\equiv j\bmod4\), draw \((u,v,w)\) from the preceding parity law, put \(S=u+v+w\), and let \(b=((j-S)\bmod4)/2\). The limiting pair \((3d-2r,\,2m-r)\) equals
\[
  \bigl(S,\ (u+b)\bmod2+(v+b)\bmod2+(w+b)\bmod2\bigr),
\]
where the second coordinate sums three individual remainders. Convergence holds with a common dimension cutoff for every choice of the maximal filling and every set of index/edit values. [Finite statistic and group interpretation](Erdos722SubgroupIndexEditCoordinates.lean) · [Joint law](Erdos722SteinerIndexEditLaw.lean)

## Counting and distinguishing the limits

The finite census and cancellation of the five frame-basis factors give the exact count in one stratum after division by \(2^{3d^2/4}\) as
\[
    \frac{\phi_d\,2^{-[2d(k+t)+(k-t)^2+Q(u,v,w)]/4}}
         {\phi_k\phi_t\phi_u\phi_v\phi_w\phi_h}.
\]
Here \(h=(d-k-t-u-v-w)/2\) must be a nonnegative integer. The finite products decrease to a limit at least \(1/4\). In fixed parity the count tends termwise to the stated weights, and a product of five geometric sequences bounds the sum. Dominated convergence also controls the sum of the absolute differences. [Frame normalization](Erdos722BinaryFrameDensities.lean) · [Exact weight](Erdos722SubgroupProfileWeights.lean) · [Summable bound](Erdos722SubgroupMassEnvelope.lean)

For a certified numerical separation, \(Q\) is \(0\bmod4\) in even parity and \(3\bmod4\) in odd parity. Removing a factor \(2^{-3/4}\) in the odd case leaves rational summands. The box \(0\le u,v,w<7\) already exceeds \(25.29\) in even parity. The odd rational box through 9 in each coordinate is below \(42.5\). The original omitted odd mass is at most \(192\cdot 8^2/2^{24}\), and \(2^{-3/4}<119/200\). These three rational bounds give the strict inequality. [Kernel-evaluated boxes](Erdos722RationalParityBoxes.lean) · [Rational reduction](Erdos722SteinerParityBoxSums.lean) · [Tail cover](Erdos722SteinerParityBoxCover.lean)

## Scope and sources

Erdős 722 asks for every \(1\le r<k\) and every sufficiently large admissible order. Keevash proved that existence theorem. This result counts labelled subgroups in the specified \(r=3,k=4\) family. Zinoviev and Zinoviev give the underlying quadrupling construction. Potapov uses Latin hypercubes to count families of Steiner quadruple systems. Brenner treats the classical three-subspace problem. Heinlein and Ihringer, §3, count finite-field subspace triples with prescribed intersections. The earlier notebook supplies the finite group parametrization. Historical priority for these limiting subgroup laws in this design family is unestablished. [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Quadrupling](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Potapov](https://old.math.nsc.ru/~potapov/sqs.pdf) · [Brenner](https://doi.org/10.1016/0021-8693(67)90016-6) · [Heinlein–Ihringer](https://backoffice.biblio.ugent.be/download/8662760/8662765) · [Preceding census](https://github.com/vincentkoc/solved-conjectures/pull/623)

The live DeepMind automorphism discussion concerns candidate groups for \(S(6,7,23)\). Left to Solve lists the host as research solved, and the Open Math Agents reductions concern existence. Searches there and in the notebook returned the finite census and earlier index-four work. [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Earlier index-four bound](https://github.com/vincentkoc/solved-conjectures/pull/556)

An independent enumeration constructed all 16 binary subspaces in dimension three and all 67 in dimension four. It checked all 40 and 86 occupied profiles, respectively, including both directions of the intersection–codimension exchange. Direct binary row ranks gave the predicted centered index/edit statistics for all 1,090 and 56,725 labelled subgroups. Exact rational summation through coordinate nine independently confirmed the finite bounds used in the separation proof.

The pinned Lean 4.33.1 host and the 273 notebook modules in the import closure were rebuilt and independently kernel-replayed. All 23 new module objects reproduced byte-for-byte. The three pinned upstream hypergraph dependencies also passed exact-name replay from source. Their independently compiled bytes differed from the Lake cache, and the headline theorem passed a separate replay against the freshly built objects. The axiom audit covered all 140 new public declarations and eight dependency declarations. Thirteen were axiom-free and the remainder used only `propext`, `Classical.choice` and `Quot.sound` or a subset. Fourteen examples and a direct host-type comparison cover the design predicate, finite strata, impossibility at the boundary, parity laws and event quantifiers. From the pinned Formal Conjectures checkout run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722SteinerIndexEditLaw`. [Scoped replay runner](../../../scripts/replay-research)
