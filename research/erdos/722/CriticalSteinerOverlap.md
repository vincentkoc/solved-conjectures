# A Poisson law for common Steiner blocks

Fix any two labelled Steiner systems \(D,T\) of type \(S(t,2t,v)\), with \(t\ge1\). Choose one permutation \(g\) uniformly from the \(v!\) point permutations and put \(Z=|gD\cap T|\). Write \(q_j=\Pr(Z=j)\), \(\lambda=1/\binom{2t}{t}\), and \(p_j=e^{-\lambda}\lambda^j/j!\). For \(v\ge\max(8t,2t^2)\),
\[
 v\sum_{j\ge0}|q_j-p_j|\le C(t).
\]
The sum equals twice the total variation distance. The constant is uniform over both designs, including nonisomorphic inputs and \(D=T\). [Quantitative theorem](Erdos722CriticalOverlapPoisson.lean) · [Literal counts and probability](Erdos722RelabellingProbability.lean)

For every \(J\ge0\) with \(v p_J\ge 2C(t)\), **every** \(0\le j\le J\) occurs under at least a \(p_j/2\) fraction of the point permutations. Thus any fixed interval occurs for every sufficiently large order carrying the two designs. At rank three, Witt's projective sublines supply actual orders \(5^d+1\) beyond any bound. The limiting mean there is \(1/20\), and the statement still applies to every pair of six-point-block systems on those orders. [Interval and probability lower bound](Erdos722PrescribedIntersectionInterval.lean) · [Cofinal six-point systems](Erdos722CriticalIntersectionSpectrum.lean) · [Projective subline construction](../Erdos722ProjectiveSublines.lean)

## Finite estimates

Write \(k=2t\) and \(L_a(t)=\sum_{a\le i<t}\binom{k}{i}2^{k-i}(k-i)!\). The Lean proof takes
\[
 C(t)=4\bigl(2(2k^2+k^2L_0(t)+L_1(t))+t^2\bigr).
\]
The exact mean is \(\mu=\binom vt/(\binom{k}{t}\binom{v-t}t)\). A Pascal recurrence bounds the number of \(t\)-sets lost by forbidding \(t\) points. It gives \(v|\mu-\lambda|\le t^2\) and \(\mu\le1\) in the stated range. [Mean identity](Erdos722CriticalMeanRatio.lean) · [Finite mean error](Erdos722CriticalMeanDecay.lean)

Choose \(A\in D\) and \(B\in T\) independently and uniformly. Compose \(g\) with a point permutation supported on \(gA\cup B\) sending \(gA\) to \(B\). The resulting overlap \(Z'\) has the size-biased law of \(Z\). Given \(A\mapsto B\), the intersection-size counts of common blocks have an exact formula in terms of the two designs' block intersections with \(A\) and \(B\). For \(0\le i<t\), the conditional expected number of common blocks meeting \(B\) in \(i\) points is at most \(\binom{k}{i}2^{k-i}(k-i)!/v^i\). Counts outside the moved points cannot change. Summing over blocks before and after the move gives
\[
 v\,\mathbb{E}|Z+1-Z'|\le 2k^2\mu+k^2L_0(t)+L_1(t).
\]
[Exact size bias](Erdos722CommonBlockSizeBias.lean) · [Conditional block law](Erdos722ConditionedCommonBlockLaw.lean) · [Intersection-size bound](Erdos722CriticalSphereDecay.lean) · [Coupling error](Erdos722CriticalCouplingTotals.lean)

The size-bias identity gives a bound for the sum of the absolute residuals in the Poisson recurrence \((j+1)q_{j+1}-\mu q_j\). A finite permutation histogram controls all residuals with the same coupling error. Changing the recurrence parameter from \(\mu\) to \(\lambda\) adds at most \(|\mu-\lambda|\). The analytic estimate uses normalization of both laws and \(\lambda\le1/2\). [Histogram estimate](Erdos722SizeBiasedAtomError.lean) · [Poisson recurrence stability](Erdos722PoissonAtomStability.lean) · [Comparison at a fixed rate](Erdos722SteinerPoissonComparison.lean)

## Scope and checks

The pinned host statement asks for a design at every sufficiently large admissible order for each \(1\le r<k\). Keevash proved that existence theorem. The overlap estimate takes two instances of its exact predicate \(\texttt{Finset.IsBlockDesign}\) at \(r=t,\ k=2t\) and counts their relabellings. Its only existence input for the concrete family is the previously checked subline construction. Caro and Yuster determine the intersection spectrum of suitably chosen pairs of rank-two designs. Barbour and Eagleson study random association under point permutations, including common edges of graphs. The earlier notebook result computes the variance for \(S(3,5,v)\). [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Caro and Yuster](https://math.haifa.ac.il/raphy/papers/intersec.pdf) · [Barbour and Eagleson](https://user.math.uzh.ch/barbour/pub/Barbour/BEagleson_Rasa.pdf) · [Earlier variance theorem](GlobalSteinerOverlap.md)

Independent enumeration of perfect matchings on 6, 8, 10 and 12 points checked 399,660 matching and ordered block-pair choices against the size-bias and exposed-block identities. At order 12 the mean was \(6/11\) and the mean absolute coupling error was \(97/297\) for the tested mover. Finite-field arithmetic also recovered the 20 affine lines of \(S(2,4,16)\) and the 130 projective sublines of \(S(3,6,26)\). Direct incidence checks and explicit relabellings gave intersection sizes \(0,1,2,3\) in each example. Their exact means were \(20/91\) and \(130/1771\).

Lean 4.33.1 independently rebuilt all 63 notebook modules in the import closure and rechecked each object by exact module name with the Lean kernel. All 30 new objects matched their strict development builds byte for byte. A separate audit checked the 80 new public declarations, four earlier declarations and eight host and scope fixtures. The new declarations use only `propext`, `Classical.choice` and `Quot.sound`. The pinned host statement retains its original `sorry`. The comparison used the pinned host sources and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

To replay the notebook proof, set `runner` to the notebook's `scripts/replay-research` and run this command from the pinned Formal Conjectures Lake checkout.

```bash
lake env python3 "$runner" Erdos722CriticalIntersectionSpectrum
```
