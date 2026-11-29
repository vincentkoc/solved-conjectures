# Two steps at the abelian Cayley–Moore bound minus two

For all sufficiently large \(m\), no finite abelian group of order \(2m^2+2m-1\) admits a set \(S\) of at most \(2m\) generators from which every element is a sum of at most two terms. This covers undirected and directed connection sets. The order is two below the usual undirected abelian Cayley–Moore bound \(2m^2+2m+1\). [Degree and basis theorems](Green33TwoSurplusOrders.lean)

More generally, put \(e=k\bmod2\) and \(2q=k^2-2-e\). For all sufficiently large odd \(k\), every ordinary two-basis in every abelian group of order \(q\) has more than \(k\) labels. The same holds for even \(k\) outside \(k\equiv9,11\pmod{15}\). The group, its rank and the basis may vary with \(k\). The threshold is uniform. These are exclusions of specific orders near the counting bound. Green 33 asks about the limiting coefficient over arbitrary cyclic orders and allows a growing gap. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## The two exceptional sums

The general order bound first forces a candidate of size at most \(k\) to have size exactly \(k\). The order is odd. Bounded-deficit reflection and translation then give a centered basis \(D=-D\). Write \(R(z)\) for the number of ordered pairs in \(D^2\) summing to \(z\) and \(d(z)\) for the number of diagonal pairs. Two extra unordered representations outside zero occur at opposite sites \(s,-s\), with \(s\ne0\). Thus
\[
R(z)+d(z)=
\begin{cases} k+e & z=0,\\2&z\ne0\end{cases}
+2\mathbf1_{s}(z)+2\mathbf1_{-s}(z).
\]
[Reflection](Green33AbelianBoundedDefect.lean) · [Opposite sites](Green33OppositeSurplusPair.lean)

Let \(f(z)\) count \(a+2b=z\) and \(g(z)\) count \(a+4b=z\), with \(a,b\in D\). In characteristic five the profile gives
\[
g(z)\equiv 2k(k^2+e+3)+(4+3(k+e)) f(z)+f(z-s)+f(z+s)\pmod5
\]
outside a union of at most \(6k\) sites. The exceptional sets are five translates of \(D\) and its image under multiplication by five. This step allows five-torsion. [Group-ring elimination](Green33FifthSurplusElimination.lean) · [Transport and exceptions](Green33SixTranslateResidues.lean)

## The weighted count

For \(r=2k\bmod3\in\{0,1\}\), set \(I(z)=\mathbf1_{\{f(z)=r+3\}}\) and \(p=(2-r)/3\). The second-dilation estimates give \(\sum_z(f(z)-r-3I(z))^2\le280k\). The density of \(I\) is close to \(p\) and its pair densities at the nonzero shifts \(s,2s\) are close to \(p^2\). The exact profile gives \(\sum g=k^2\) and \(\sum g^2\le3k^2+4k\). Counting both mixed sums by their common first label controls \(\sum_z g(z)f(z+v)\) uniformly in \(v\). A quadratic inequality transfers this control to \(\sum_z g(z)I(z+v)\), with limiting normalized value \(2p\). [Atom estimates](Green33FifthAtomEstimates.lean) · [Mixed correlation](Green33SecondFourthCorrelation.lean) · [Energy](Green33OppositeTestEnergy.lean) · [Weighted moments](Green33FifthWeightedMoments.lean)

Each of seventeen rows gives a pointwise lower bound involving \(2g(z)^2\), \(g(z)\), the three bits at \(z-s,z,z+s\), and their pair products. The congruence determines \(g(z)\bmod5\) at every good triple. The bound is checked on all eight triples, with a quadratic estimate for large \(g(z)\) and a penalty of 2048 per exception. The coefficients cancel any dependence on the triple density when summed. The smallest normalized margin is \(2/9\). Errors of at most \(q/10^6\) per statistic suffice, and the proof obtains this tolerance for \(k\ge10^{30}\) in the centered regular case. [Exact rows](Green33FifthPatternCertificates.lean) · [Averaging](Green33FifthPatternAverage.lean) · [Error tolerance](Green33FifthMarginTolerance.lean) · [Contradiction](Green33CrossDilationContradiction.lean)

The singular class \(k\equiv1\bmod3\) is already excluded at bounded squared deficit. For odd \(k\equiv6\bmod15\), the group order is divisible by three. A nontrivial cubic character gives an integral square equal to \(4k+13\) or \(4k-11\). These are 2 and 3 modulo five. [Singular sizes](Green33AbelianDeficitOrders.lean) · [Cubic quotient](Green33CubicQuotientAtSix.lean)

## Scope and checks

Leung and Zhou rule out the exact abelian Cayley–Moore order in even degrees greater than four. He and Zhou give nonexistence results at defect one for infinitely many dimensions. Xu and Zhou study almost-perfect **packings**, with one extra group element. The result above concerns **covering** at order two below the Lee-sphere size. The even-budget statement also concerns the order one below \(2m^2\) for \(k=2m\), near the diameter-six anticode setting of Zhang and Ge. [Leung–Zhou](https://arxiv.org/abs/1808.08520) · [He–Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Xu–Zhou](https://arxiv.org/abs/2210.03361) · [Zhang–Ge](https://arxiv.org/abs/2212.12212)

The large-size qualification matters. In the cyclic group of order eleven, \(\{0,\pm1,\pm3\}\) covers in two sums. In the cyclic groups of orders 23, 39 and 59, direct enumeration found no centered inverse-closed basis at the respective budgets 7, 9 and 11, among 165, 3,876 and 118,755 centered candidates. The proof works without enumerating groups. The focused Lean 4.33.1 replay starts at **Green33TwoSurplusOrders**. Codex assisted with the formalization. [Replay](../README.md#replay)
