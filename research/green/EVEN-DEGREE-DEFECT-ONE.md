# Eventual exclusion at abelian Cayley–Moore defect one

Every sufficiently large even degree \(2m\) excludes diameter at most two on any abelian group of order \(2m^2+2m\). More precisely, for every set \(S\) of at most \(2m\) generators, the sumset \((S\cup\{0\})+(S\cup\{0\})\) misses a group element. Directed generators are allowed, and the threshold is uniform over groups. For odd \(k=2m+1\), the underlying theorem excludes every ordinary basis on at most \(k\) labels at \(2q=k^2-1\). [Theorems](Green33EvenDegreeDefectOne.lean)

He and Zhou ask for the even degrees admitting a diameter-two abelian Cayley graph one vertex below the Moore order \(2m^2+2m+1\). They exhibit examples at \(m=1,2\) and establish nonexistence for infinitely many \(m>2\). The present result leaves a finite range of dimensions unclassified. Leung and Zhou address exact tilings at the Moore order. The almost-perfect Lee *packing* problem instead allows an extra group element. The notebook statement uses the ordinary full-sumset hypothesis of pinned Green 33, whose asymptotic existence question remains open. [He–Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Leung–Zhou](https://arxiv.org/abs/1808.08520) · [Zhou–Zhou](https://arxiv.org/abs/2210.04550) · [Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## The two possible binary quotients

The order bound forces the budget to equal the cardinality \(k\) of the putative basis. Bounded deficit gives a reflection center. Odd cardinality supplies a fixed label, so translation produces a centered basis \(D=-D\). Write \(u=|D\cap G[2]|\). The complete reflection profile forces \(u=1\) or \(3\), and \(T=|G/2G|=u+1\). There is at most one noncentral surplus site \(s\), contributing \(E=3-u\) ordered plus diagonal representations above the baseline. When \(E=2\), the site is a nonzero involution in \(2G\). In the \(T\) quotient cosets the values \(T|D_i|-k\) have one exceptional color, with possible values \(\pm1,\pm3\). [Surplus profile](Green33EvenOrderSurplusProfile.lean) · [Quotient](Green33EvenOrderQuotientSize.lean) · [Colors](Green33ExactBinaryColors.lean)

Let \(f(z)\) count ordered labels \(a+2b=z\), and \(g(z)\) count \(a+4b=z\). For \(k\equiv1\bmod3\) the known sixth-root bound excludes fixed deficit. In the other classes put \(r=2k\bmod3\) and \(I=1_{f=r+3}\). At every point outside \(D,(D+s),5D\), where \(5D\) denotes the dilation, the fifth-power identity gives
\[
g(z)\equiv 2k(k^2+2)+2(T|D_i|-k)-2(k+u-2)f(z)-2E f(z-s)\pmod5,
\qquad z\in i.
\]
The term depending on \(i\) comes from the image of the doubled uniform group sum. The proof permits all fibers of doubling and fourth dilation allowed by \(T\). [Fifth-power identity](Green33EvenOrderFifthIdentity.lean) · [Coefficient computation](Green33EvenOrderFifthResidue.lean) · [Singular sizes](Green33AbelianDeficitOrders.lean)

## Conditional energies and certificates

In each coset the normalized first moments of \(f,g\) approach two. Cauchy's inequality on the complementary cosets gives an upper bound of six plus a vanishing error for the conditional second moment of \(g\). The mean of \(I\) approaches \(p=(2-r)/3\) in each coset. At a nonzero shift its global pair frequency approaches \(p^2\), and the mixed moment of \(g\) and the shifted \(I\) approaches \(2p\) globally. The certificate uses the conditional energy and the global mixed correlations at exactly these strengths. [Slice energy](Green33BinarySliceEnergy.lean) · [Local moments](Green33LocalFourthMoments.lean) · [Global mixed estimate](Green33EvenOrderCrossMoments.lean)

Forty cases combine the two quotient types with the eligible odd residue classes modulo sixty. Each integer inequality uses both bits \(I(z),I(z-s)\) when \(E=2\), and one bit when \(E=0\). The fifth-power congruence restricts the possible fourth-dilation counts. Each exceptional site incurs a penalty of 32,768. Summing the inequalities gives a strictly positive margin against the moment bounds once the explicit centered estimates apply at \(k\ge10^{36}\). The threshold of the unrestricted theorem also incorporates the earlier uniform reflection and singular-size thresholds. [Integer certificates](Green33BinaryCosetCertificates.lean) · [Statistical contradiction](Green33BinaryStatisticsObstruction.lean) · [Regular classes](Green33EvenOrderClassExclusion.lean)

The focused Lean 4.33.1 replay starts at **Green33EvenDegreeDefectOne**. Its closure contains 168 notebook modules. The 30 new source files print 53 axiom reports. Codex assisted with the formalization. [Replay](../README.md#replay)
