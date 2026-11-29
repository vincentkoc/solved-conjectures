# The cost of omitting quotient classes

Let \(A+A=\mathbb Z/(MP)\), with \(M\ge3\). If \(A\) misses any one class modulo \(M\), then
\[
  |A|+\frac{M-1}{2}\ \ge\ \sqrt{\frac{2(M-1)^2}{M-2}}\sqrt P.
\]
After dividing by \(\sqrt{MP}\), the leading coefficient is \(\sqrt{2+2/[M(M-2)]}\). For \(M=3\) it is \(\sqrt{8/3}\). This holds for every positive cofactor \(P\), including cofactors sharing primes with \(M\). [Cyclic theorem](Green33CyclicOmittedCosetCost.lean)

The coefficient is exact for the *real ordered-pair relaxation* on a quotient missing a class. For a prescribed support of \(s\) classes, every ordinary basis obeys
\[
 |A|+s/2\ \ge\ \sqrt{\frac{2s(M-1)}{s-1}}\sqrt P \qquad(s\ge2).
\]
When \(2\le s\le M-2\), each fixed cyclic support admits a strictly larger coefficient \(c(S)\) in this inequality, uniform over every \(P\) and every supported basis. The compactness proof establishes existence of the improvement. [Finite transfer](Green33QuotientSupportTransfer.lean) · [Uniform gap](Green33UniformSupportGap.lean)

## The real minimization problem

For a real weight \(w\) on a finite abelian group of order \(M\), put \(W=\sum_xw_x\) and \(C_z=\sum_xw_xw_{z-x}\). If \(C_z\ge t\) for every \(z\) and \(w\) vanishes outside \(s\) prescribed elements, then
\[
 (M-1)t+\sum_xw_x^2\le W^2,\qquad s(M-1)t\le (s-1)W^2 .
\]
Indeed \(R=C-t\) is nonnegative with mass \(E=W^2-Mt\). For every nontrivial character \(\chi\), the convolution identity gives \(|\widehat w(\chi)|^2=|\widehat R(\chi)|\le E\). Summing by Parseval gives the first estimate. Cauchy–Schwarz on the support gives the second. [Fourier estimate](Green33WeightedConvolutionSpectrum.lean) · [Support bound](Green33ProperSupportFloor.lean)

Set \(t=2\) and prescribe \(w_a=0\). The profile taking the constant \(\sqrt{2/(M-2)}\) off \(a\) attains squared mass \(2(M-1)^2/(M-2)\). At \(2a\) the unscaled mask has \(M-1\) representations, and at every other residue it has \(M-2\). This proves the exact minimum for \(M\ge3\) in every finite abelian group. The finite basis estimate uses the corrected fiber weights \((|A_x|+1/2)/\sqrt P\) on the prescribed support. The half counts for equal-summand representations and accounts for the additive \(s/2\). Realizing an optimal real profile by actual bases is a separate construction question. [Minimum and witness](Green33OmittedClassOptimum.lean) · [Ordinary pair capacities](Green33FiniteProfileFeasibility.lean)

## Why the cyclic inequality becomes strict

Equality forces constant weights on the support. At the same time, Parseval applied to the surplus gives \(\sum_zR_z^2=E^2\). Thus the surplus lies at a single center \(c\). When \(t>0\), the support is invariant under \(x\mapsto c-x\). Its ordered sum row has size \(s\) at \(c\) and the same integer size \(L\) everywhere else. Reflection then identifies its off-center sum counts with its nonzero difference counts. [Surplus rigidity](Green33SupportFloorEquality.lean) · [Constant weights](Green33FlatSupportEquality.lean) · [Integer rows](Green33OptimalProfileRows.lean)

Such a nontrivial cyclic difference set would have multiplier \(-1\). The classical exclusion is Johnsen's Corollary 3.7. The formal proof uses parity. If \(L\) is odd, every off-center row contains a double, so \(s\ge M-1\). If \(L\) is even, every point with a unique double in the support doubles to \(c\). When the group has one nonzero involution \(h\), at most one point of the support lies outside the row at \(c+h\). This gives \(s\le L+1\), and the identity \(s(s-1)=(M-1)L\) forces \(s\ge M-1\) for \(s\ge2\). With no involution the support has at most one point. [Johnsen, *The inverse multiplier for abelian group difference sets*](https://doi.org/10.4153/CJM-1964-076-5) · [Row parity](Green33ReflectedRowParity.lean) · [Counting obstruction](Green33DifferenceRowObstruction.lean) · [Cyclic strictness](Green33CyclicProperSupport.lean)

The restriction on the doubling kernel matters. In \(\mathbb F_2^4\), the six elements \(0,e_1,e_2,e_3,e_4,e_1+e_2+e_3+e_4\) have six ordered representations at zero and two at every nonzero element. Their indicator attains the support bound while omitting ten classes. This is the classical \((16,6,2)\) example listed by Nilson and Cameron, entry 8. [Finite certificate](Green33BinarySupportEquality.lean) · [Nilson and Cameron, §4](https://www.diva-portal.org/smash/get/diva2%3A963076/FULLTEXT01.pdf)

## Relation to Green 33

The pinned problem asks for infinitely many positive cyclic orders with an ordinary full two-sumset and normalized size approaching \(\sqrt2\). It imposes no quotient support restriction. The finite estimate excludes a fixed omitted class for near-optimal bases along multiples of \(M\). The unrestricted existence question remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Tracking issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/problems/Green33.green_33) · [OMA integer normalization](https://github.com/lefttosolve2/open-math-agents/pull/116452)

The earlier fixed-index theorem gives the limiting size of every coset for a family that already approaches the Green coefficient. The estimate here gives the exact one-hole cost in the finite real program and transfers it to each cofactor. [Critical coset sizes](Green33CriticalCosetMass.lean)

An independent integer enumeration tested all 88,569 profiles with entries in \(\{0,1,2\}\) at cyclic orders 2 through 10. Among the 74,616 profiles with a positive minimum row, 122 attained equality at their actual support size. None of those supports omitted two or more classes.

The replay targets are **Green33CyclicOmittedCosetCost** and **Green33BinarySupportEquality**. The checkout replay freshly kernel-checked all thirteen new modules and the Fourier dependency, with 59 named axiom reports. The other 22 modules and 105 reports matched the previous dependency-closed kernel receipt. Ten additional reports accompanied the comparison with the pinned statement and its ordinary ordered rows. All reports use standard Lean axioms. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
