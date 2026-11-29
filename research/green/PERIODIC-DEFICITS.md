# Periodic obstructions to bounded deficits

Fix \(H\ge0\) and \(\varepsilon>0\). There is a modulus \(M>0\) and a set \(B\) of at most \(\varepsilon M\) residue classes with the following property. If a finite abelian group \(G\) has a set \(A\) satisfying
\[
 A+A=G,\qquad |A|\le k,\qquad k^2\le 2|G|+H,
\]
then \(k\bmod M\in B\). The same \(M,B\) work for every group and every budget. Thus the eligible budgets have **upper Buck density zero**, including those at the exact abelian Cayley–Moore order. The Lean proof has no external nonexistence hypothesis. [All budgets and exact sizes](Green33AllPeriodicDeficits.lean) · [Finite periodic covers](Green33PeriodicCovers.lean)

The proof treats the signed gap \(k^2-2|G|\). Away from \(-1\), fixed primes three modulo four give a quadratic certificate. At \(-1\), the basis leads to the exact Moore character recurrence. Primes five modulo eight then supply one usable budget residue each. [Nonperfect orders](Green33NonperfectPeriodicDeficit.lean) · [Moore character law](Green33MooreCharacterLaw.lean) · [Selected root](Green33MooreHalfOrbit.lean)

## An integer quadratic equation

For a fixed prime \(p\equiv3\bmod4\) dividing \(q\), every sufficiently large bounded-deficit basis is reflected. Write \(s=\sqrt{k}\). In the centered quotient of order \(p\), the sum of the \(p-1\) real nontrivial character coefficients is an even integer \(2t\). Let \(\sigma_i\) be their leading signs and let \(F\) double the character index. The sign sum \(u=\sum_i\sigma_i\) is even and \(\sum_i\sigma_i\sigma_{Fi}=4m+2\). Summing the two-term expansion produces an odd integer \(z=2t+2m+1\) with
\[
 |u|\le p-1,\qquad |z-su|\le (p-1)(H+6)/(2s).
\]
For large \(s\) the error is less than one, so \(u\ne0\). Factoring the difference of two squares gives
\[
 z^2=u^2 k+e,\qquad e\equiv1\bmod4,\qquad
 |e|\le(p-1)(H+6)(1+2(p-1)).
\]
This leaves finitely many possibilities for \((u,e)\) at each fixed prime. [Parity calculation](Green33OddTraceParity.lean) · [Real-scale trace](Green33ParityRationalTrace.lean) · [Quadratic certificate](Green33PrimeQuadraticForms.lean)

For any auxiliary prime \(\ell>|u|\) congruent to three modulo four, choose a residue of \(k\) that makes \(u^2k+e=-1\bmod\ell\). No square takes that value. The divergent reciprocal sum in this progression supplies a finite prime product with arbitrarily small totient ratio. The surviving residues for \(k\) lie in one translate of its reduced classes. Finite unions preserve the periodic covering property, including the finite initial range before the trace bound applies. [Quadratic residue covers](Green33QuadraticResidueCovers.lean) · [Fixed-prime result](Green33PrimePeriodicDeficit.lean) · [Reciprocal primes](../arxiv/1104.1579/CunninghamPrimePeriodSupply.lean)

Write \(j=k^2+2-2q\), with \(0\le j\le H+2\) for exact sizes. At \(j=0\), the signed gap \(-2\) is a square at primes three modulo eight. Every nonnegative gap is a square at primes \(-1\bmod 8(H+2)!\). For each gap, choose a finite set of these primes. A selected prime dividing \(q\) gives the preceding quadratic certificate. If all selected primes are coprime to \(q\), the equation \(k^2+2=2q+j\) excludes at least one class per prime and CRT again gives a thin periodic cover. Only \(j=1\) escapes this sieve, since \(-1\) has no square root at primes three modulo four. For \(k>H+2\), a basis using at most \(k\) labels and attaining the required order necessarily uses all \(k\). [Splitting progressions](Green33NonperfectGapSupply.lean) · [Signed gaps](Green33NonperfectPeriodicDeficit.lean) · [Budget transfer](Green33PeriodicLeeCovering.lean)

## The selected residue at the Moore order

Take a prime \(p=4s+1\equiv5\bmod8\). Then \(s\) is odd and \(h=2^s\) satisfies \(h^2=-1\bmod p\). Exactly one root \(a\in\{h,-h\}\) satisfies \((-2a)^s=1\). When \(k\equiv a\bmod p\) and \(2|G|=k^2+1\), there is a quotient of \(G\) of order \(p\). Use its nontrivial character values \(x_i\) on the centered basis, indexed by the nonzero residues \(i\). The exact counting identity gives \(x_{2i}=k-1-x_i^2\), and symmetry gives \(x_{-i}=x_i\). [Character law](Green33MooreCharacterLaw.lean) · [Root selection](Green33MooreHalfOrbit.lean)

After \(s\) doublings the pair \(x_i,x_{hi}\) swaps. If they differed, factoring the successive differences would give
\[
 \prod_{j=0}^{s-1} -(x_{2^ji}+x_{2^jhi})=-1.
\]
Each coefficient is an integer polynomial in a primitive \(p\)-th root of unity with value \(k\) at one. The cyclotomic polynomial takes value \(p\) at one, so this identity would imply \((-2k)^s=-1\bmod p\). The selected root forces \(x_i=x_{hi}\). [Polynomial specialization](Green33MooreHalfOrbit.lean) · [Order-four invariance](Green33MooreQuarterSymmetry.lean)

The positive-sign frequencies are stable under multiplication by \(h\). Taking their product shows \(h^{\#\mathrm{positive}}=1\). A balanced trace would have \(2s\) positive frequencies, impossible because \(h^{2s}=-1\). The central trace is integral, so the two-term expansion now gives \(z^2=k u^2+e\) with \(0<|u|\le2p\) and \(|e|\le3p(1+4p)\), once \(k\ge(3p+1)^2\). This makes the eligible budgets within the selected residue periodically negligible. Avoiding every selected residue in a finite family costs one class per prime. The divergent reciprocal sum over primes five modulo eight completes the sieve. [Central trace](Green33MooreCentralTrace.lean) · [Sign count](Green33MooreQuarterTrace.lean) · [Finite certificate](Green33MooreQuadraticCertificate.lean) · [Periodic sieve](Green33AllPeriodicDeficits.lean)

## The equality case and lattice coverings

If \(2q=k^2+1\), then \(k=2n+1\) and \(q=2n^2+2n+1\). A reflected set of odd size has a fixed point of its reflection. Translate this point to zero and remove it. The remaining symmetric connection set has exactly \(2n\) distinct nonzero elements. Adjoining zero and taking two sums covers the group. Conversely every such finite abelian connection set supplies a full ordinary basis with equality at the stated order. These are the cardinality, symmetry and diameter conditions in the Cayley formulation of Leung and Zhou. [Connection-set proof](Green33CayleyEqualityBasis.lean) · [Exact reduction](Green33PeriodicCayleyReduction.lean)

For fixed \(t\), the dimensions admitting a finite-index lattice \(L\subseteq\mathbb Z^n\) of Lee covering radius at most two and \(2n^2+2n+1-[\mathbb Z^n:L]\le t\) have upper Buck density zero. The proof passes to the finite quotient, uses the signed coordinate images and zero, and pulls periodic covers back along \(2n+1\). Surplus zero is included. [All lattice dimensions](Green33AllPeriodicDeficits.lean) · [Lee metric and subgroup index](Green33LeeLatticeCover.lean)

Leung and Zhou's Theorem 1.1 and Corollary 1.3 exclude every perfect lattice and every equality graph in the relevant dimensions \(n\ge3\). Their published result also implies the equality-size part through the formal reduction. The selected-root argument above proves the density statement directly in Lean. [Leung and Zhou](https://arxiv.org/abs/1808.08520) · [Reduction and conditional application](Green33PeriodicCayleyReduction.lean)

He and Zhou study defect-one abelian Cayley graphs. The present bound applies to arbitrary fixed positive surplus and permits a finite union of exceptional residue classes with arbitrarily small total density. Green 33 allows relative error tending to zero and remains open. [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Earlier bounded-deficit estimates and literature](BOUNDED-ABELIAN-DEFICITS.md) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)

Finite checks enumerated 147,808 centered candidates in six small groups and checked 149,226 local quadratic residue conditions. Tests of the selected root at all 168 primes five modulo eight below 5,000 covered 95,458 four-point orbits. All three centered order-13 witnesses satisfy the selected residue and the invariance. Both order-five witnesses fall in the other residue and fail invariance. The focused Lean 4.33.1 replay rooted at **Green33AllPeriodicDeficits** checks 94 notebook modules. The 19 touched Lean files include 32 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
