# A fifth-power obstruction at orders \(2m^2-1\)

For all sufficiently large \(m\equiv1\pmod 5\), every ordinary two-basis of every abelian group of order \(2m^2-1\) contains at least \(2m+1\) elements. The threshold is uniform in the group. In particular, the cyclic group of each such order requires at least one more element than the unconditional bound \(2|G|\le |D|^2+2\) gives after rounding. Green's normalized existence question remains open. [Abelian and cyclic statements](Green33FifthOrdinaryGap.lean) · [Unconditional order bound](Green33ReflectionRigidity.lean) · [Pinned Green 33 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

Zhang and Ge classify linear diameter-perfect Lee codes of distance six. Their Theorem 2.6 uses an inverse-closed set of size \(2m\) in a group of order \(2m^2+1\). Leung and Zhou previously used group-ring power identities for lattice tilings by radius-two Lee spheres. The order tested here is two smaller than \(2m^2+1\). The proof begins with an arbitrary ordinary basis, derives reflection and keeps the extra representation terms in the group ring. [Zhang and Ge, Theorem 2.6 and §3](https://arxiv.org/abs/2212.12212) · [Leung and Zhou, Eq. 9](https://arxiv.org/abs/1808.08520) · [Prior third-power estimates](DILATED-CUBIC-DEFICIT.md)

## The two surplus sites

Write \(q=2m^2-1\) and \(k=2m\). The order bound already excludes every smaller size for \(m\ge2\). Suppose \(|D|=k\), so \(k^2=2q+2\). At bounded deficit every sufficiently large basis is reflected. Since \(q\) is odd we can move its center to zero. In this normalization \(D=-D\) and \(0\notin D\). For \(R(z)=\#\{(a,b)\in D^2:a+b=z\}\) and \(d(z)=\#\{a\in D:2a=z\}\), \(R+d\) counts unordered representations twice. At zero it equals \(k\). Away from zero it equals two everywhere except at a single pair of sites \(s,-s\), where it equals four. This follows from the total mass, evenness and reflection symmetry. [Centering](Green33FifthCenterArithmetic.lean) · [Parity](Green33PairedCountParity.lean) · [Exact surplus profile](Green33OppositeSurplusPair.lean)

Put \(F_j(z)=\#\{(a,b)\in D^2:a+jb=z\}\). Work in the group algebra over \(\mathbb F_5\). Since \(k\equiv2\pmod5\), the central error vanishes there. Squaring the mask relation for \(D\), substituting the one for \(2D\), and multiplying by the mask of \(D\) gives
\[
 F_4(z)\equiv 3+F_2(z-s)+F_2(z+s)\pmod5
\]
outside \(D\), \(D+2s\), \(D-2s\) and \(5D\). Their union has size at most \(4k\). The finite mixed-energy estimate yields \(\sum F_4^2\le3k^2+4k\), while \(\sum F_4=k^2\). [Ring calculation](Green33FifthElimination.lean) · [Fourth dilation](Green33FourthDilatedMask.lean) · [Exceptional set](Green33ShiftedDilationResidues.lean) · [Energy estimate](Green33PairedSurplusEnergy.lean)

## Contradiction in the two regular classes

Set \(r=2k\bmod3\). The cubic deficit bound already excludes \(k\equiv1\pmod3\) at this fixed deficit, since \(q\) is coprime to six. In the two remaining classes \(r\in\{0,1\}\), the third-power estimates put \(F_2\) on \(\{r,r+3\}\) outside \(O(k)\) sites. The upper atom has density \(p=(2-r)/3+O(k/q)\). Its pair density at the nonzero shift \(2s\) is \(((2-r)/3)^2+O(k/q)\). [One-site certificate](Green33DilatedCounts.lean) · [Shifted certificate](Green33DilatedShiftBudget.lean)

| \(r\) | Lower bound from the fifth-power residues, per group element | Upper bound from moments |
| --- | --- | --- |
| 0 | Mean of \(F_4\) at least \(23/9-O(k/q)\) | \(k^2/q=2+2/q\) |
| 1 | Mean of \(F_4^2-5F_4\) at least \(-28/9-O(k/q)\) | At most \((-2k^2+4k)/q=-4+O(k/q)\) |

For example, with \(r=0\) the shifted inputs have zero, one or two upper values with limiting probabilities \(1/9,4/9,4/9\). The corresponding least nonnegative residues of \(F_4\) are \(3,1,4\). With \(r=1\) the least possible values of \(F_4^2-5F_4\) in the three residue classes are \(0,-6,-4\). The finite proof bounds the contribution of every exception before summing. It obtains \(k\le10^6\) for a centered witness satisfying either regular congruence. The earlier uniform reflection and cubic estimates supply the eventual cutoff for arbitrary bases. [Pointwise costs](Green33FifthMomentCosts.lean) · [Histogram aggregation](Green33ShiftedFifthHistogram.lean) · [Finite bound](Green33RegularFifthBound.lean)

Direct enumeration at \(m=2,3\) checked the full ring identity, including its exceptional terms, at all 65 residues of the five normalized reflected witnesses containing the unit label \(1\). The focused Lean 4.33.1 replay starts at **Green33FifthOrdinaryGap** and covers 107 notebook modules. The 13 proof files print 27 axiom reports. Codex assisted with the formalization. [Replay](../README.md#replay)
