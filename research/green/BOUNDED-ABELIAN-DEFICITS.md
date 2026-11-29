# Bounded deficits in finite abelian groups

Fix an integer \(H\ge0\). The set of budgets \(k\) for which **some** finite abelian group \(G\) has a full ordinary two-basis \(A\), with \(|A|\le k\) and \(k^2\le 2|G|+H\), has natural density zero. The exceptional set is taken after allowing every group and every basis. The same statement holds for exact cardinalities. [Exact sizes](Green33AbelianDefectDensity.lean) · [Size budgets](Green33AbelianDefectBudgets.lean)

Two consequences give the result in familiar parameters.

- Let \(M(k)\) be the largest cyclic order with an ordinary two-basis of size at most \(k\). For every fixed \(H\), the fraction of budgets below \(K\) with \(k^2-2M(k)\le H\) tends to zero. Thus the deficit diverges in natural density. The at-most-\(k\) convention agrees with Graham–Sloane's ordinary largest-order function for large budgets. [Maximum-order theorem](Green33CyclicMaximumDeficit.lean) · [Conventions and small sizes](MAXIMAL-ORDERS.md) · [Graham and Sloane](https://doi.org/10.1137/0601045)
- Fix \(t\ge0\). The dimensions \(n\) that admit a subgroup \(L\le\mathbb Z^n\) of finite index, with every \(x\) at Lee distance at most two from \(L\) and \([\mathbb Z^n:L]\ge 2n^2+2n+1-t\), have natural density zero. Here \(2n^2+2n+1\) counts the vectors in the radius-two Lee ball, and \(t\) bounds the surplus of that ball over the index. [Literal lattice predicate and limit](Green33LeeLatticeCover.lean)

## From bounded deficit to a prime quotient

The notebook's uniform order bound is \(2|G|\le k^2+2\) for an exact-size full basis. Its asymmetric order estimate forces every sufficiently large bounded-deficit witness, uniformly in \(G\), to have a center \(c\) with \(c-A=A\). At such a center, the signed error formed from the ordered representation count and its diagonal correction has total variation at most \(k^2-2|G|+4\le H+4\). [Uniform reflection obstruction](Green33AsymmetricOrderGap.lean) · [Signed error](Green33CoreSignedError.lean) · [Bounded-deficit cutoff](Green33AbelianBoundedDefect.lean)

Every prime divisor \(p\) of \(|G|\) supplies a surjection onto \(\mathbb Z/p\mathbb Z\), by the finite abelian group structure theorem. For odd \(p\), center the image and write \(x_\chi\) for its real nontrivial character coefficients. They satisfy \(\lvert x_\chi^2+x_{2\chi}-k\rvert\le B\), with \(B=H+4\). For \(s=\sqrt k\ge B+2\) and signs \(\sigma_\chi\), the second-order estimate reads
\[
 \left|x_\chi-\sigma_\chi s+
   \tfrac12\sigma_\chi\sigma_{2\chi}\right|\le (B+2)/(2s).
\]
Fourier inversion places an integer fiber imbalance \(z\) within \(O_{H,p}(1/s)\) of \(sT+V\), with \(|T|\ge1\). The finitely many values of \(T,V\) come from sign patterns and fiber choices. Consequently \(k\) lies a bounded distance from \((|z-V|/|T|)^2\). As \(k<K\), only \(O_{H,p}(\sqrt K)\) imbalance values occur. This yields the same bound on the **number of sizes**, uniformly over the groups whose orders are divisible by \(p\). [Prime quotient](Green33AbelianPrimeFactors.lean) · [Spectral expansion](Green33CoreSpectralSigns.lean) · [Window encoding](Green33AbelianBoundedDefect.lean) · [Prime count](Green33AbelianDefectCounts.lean)

## Removing the prime restriction

Write \(2|G|=k^2+2-j\), where \(0\le j\le H+2\). For every prime \(p\equiv1\bmod 8(H+2)!\), all the values \(j-2\) in this range are squares modulo \(p\), including zero. This follows from quadratic reciprocity for the odd prime factors, the supplement for 2, and the square root of \(-1\). For each \(j\) and each finite set \(S\) of these primes, CRT gives a shift so that a size whose group order avoids every \(p\in S\) belongs to a translate of the reduced residues modulo \(P=\prod_{p\in S}p\). [Splitting progression](Green33DefectResidues.lean) · [Translated residue bound](Green33ReducedResidueCount.lean)

If \(C_H(K)\) counts all eligible sizes below \(K\), and \(C_{H,p}(K)\) those admitting a group with \(p\mid |G|\), then
\[
 C_H(K)\le\sum_{p\in S}C_{H,p}(K)+
 (H+3)\bigl(\lfloor K/P\rfloor+1\bigr)\varphi(P).
\]
The notebook's reciprocal-prime theorem for reduced progressions lets one choose \(S\) with \(\varphi(P)/P\) arbitrarily small. Fix \(S\), divide by \(K\), and let \(K\) grow. Each fixed-prime contribution vanishes. For \(k>H+2\), any admissible size budget must be attained at exactly \(k\) by the ordinary order bound. [Finite partition](Green33DefectPartition.lean) · [Prime density sieve](Green33PrimeDensitySieve.lean) · [Reciprocal-prime supply](../arxiv/1104.1579/CunninghamPrimePeriodSupply.lean)

## Lattice coverings and scope

In \(G=\mathbb Z^n/L\), the images of \(0,\pm e_1,\ldots,\pm e_n\) give a size budget \(2n+1\). Every integer vector of Lee weight at most two is a sum of two vectors from this list. If the lattice covers at that radius and has surplus at most \(t\), its quotient meets the deficit threshold \(H=2t\). The map \(n\mapsto 2n+1\) transfers density zero back to the dimension parameter. This includes repeated coordinate images and involutions. [Coordinate quotient](Green33LeeCoverSurplus.lean) · [Lee weight and subgroup index](Green33LeeLatticeCover.lean)

Leung and Zhou exclude perfect radius-two lattice Lee tilings in every dimension \(n\ge3\). He and Zhou give nonexistence conditions for abelian Cayley graphs of even degree and diameter two with defect one. Xu and Zhou treat almost-perfect linear **packings**. Chen, Huang and Luo's 2026 preprint treats exact tilings by arbitrary center sets and states a strict covering density gap for each fixed dimension and radius. Here the lattice covering surplus \(t\) stays fixed while the dimension varies. [Leung and Zhou](https://arxiv.org/abs/1808.08520) · [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Xu and Zhou](https://www.wcc2022.uni-rostock.de/storages/uni-rostock/Tagungen/WCC_2022_paper_29.pdf) · [Chen, Huang and Luo](https://arxiv.org/abs/2610.34291)

Green 33 asks for unbounded cyclic orders with relative error tending to zero. A bounded square deficit is much more restrictive. The result here permits infinitely many exceptional sizes. DeepMind recorded the problem statement in its formalization PR. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement formalization](https://github.com/google-deepmind/formal-conjectures/pull/3613)

Finite checks examined 17,468 subsets of small cyclic and product groups, including 9,974 full bases and 2,488 full bases with deficit at most 12. The radius-two check includes lattice quotients of orders 5 and 13 at zero surplus and order 12 at surplus one. A joint Lean 4.33.1 replay of **Green33LeeLatticeCover**, **Green33CyclicMaximumDeficit**, and the prior **Green33ExceptionalBasisSizes** checks 79 notebook modules. The 30 axiom reports in the touched proof modules use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
