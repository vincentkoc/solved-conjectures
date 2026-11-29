# Overlap between parity self-sums in Green 33

Let \(D=2A\cup(1+2C)\) be an ordinary two-basis of \(\mathbb Z/(2v)\), with \(A,C\subseteq\mathbb Z/v\), \(a=|A|\), \(k=|D|\) and \(B=\max(0,k^2+2k-4v)\). Along any sequence with \(v\to\infty\) and \(k/\sqrt{2v}\to\sqrt2\), the number of residues in \((A+A)\cap(C+C)\) tends to infinity. Every ordinary basis admits the displayed split, using its literal even and odd labels. The result allows the squared-size surplus to grow. [Canonical coordinates](Green33ParityOffsetOverlap.lean) · [Divergence theorem](Green33OffsetDivergence.lean)

More precisely, put \(I(t)=|(t+A+A)\cap(1+C+C)|\). Whenever \((a^2+B)\operatorname{ord}(t)>Bv\),
\[
 (v-|A+A|)(a^2+B)\le 2vB I(t).
\]
For each real \(s<1/4\), all such offsets satisfy \(B I(t)>sv\) at all sufficiently late indices. Here \(a^2/v\to1\), \(|A+A|/v\to1/2\), and \(B/v\to0\). In particular \(t=1\) eventually qualifies and subtracting the carry gives the unshifted intersection. The finite estimate comes from counting the growth of a sumset under consecutive translates. [Finite estimate](Green33ParityOffsetOverlap.lean) · [Uniform normalized bound](Green33CriticalOffsetOverlap.lean)

## Finite coset estimate

In a finite abelian group of order \(q\), take an ordinary two-basis of size \(k\) and any \(B\ge0\) with \(k^2+2k\le2q+B\). Take two cosets of embedded copies of a finite abelian group and project their basis layers independently onto a common quotient of order \(m\) using surjective homomorphisms. Write \(a,c\) for the original layer sizes. For \(S\) in the quotient with \(|S|=s\), count the labeled solutions of \(\pi(x)-\sigma(y)+u-w=z\), where \(u,w\in S\). Their number \(T(z)\) satisfies
\[
 |mT(z)-acs^2|\le Bs(m-s).
\]
Thus every residue occurs if \((ac+B)s>Bm\). The proof uses the character sum bound on each projected layer and Plancherel for the translated indicator of \(S\). Applying this with an arithmetic progression and bounding the boundary between consecutive translates gives the parity estimate. [Smoothed counts](Green33SmoothedDifferenceCounts.lean) · [Coset estimate](Green33CosetDifferenceMixing.lean) · [Progression argument](Green33LargeOrderOverlap.lean) · [Alon and Bourgain on character bounds and additive expansion](https://www.math.tau.ac.il/~nogaa/PDFS/multip3.pdf)

## One repeated mixed sum at prime inner orders

Suppose \(v\) is prime and \(|A||C|=v+1\). The odd residues give \(A+C=\mathbb Z/v\), so one mixed sum occurs twice and all others once. Shinohara’s theorem on one-overlapped factorizations supplies a reflection center for each factor. The module proves this known finite abelian result using the common energy of the sum and difference counts and cancellation of their nonzero Fourier coefficients. [Shinohara, *Thin Lehman matrices arising from finite groups*](https://www.sciencedirect.com/science/article/pii/S0024379511001819) · [Sakuma and Shinohara, Theorem 2.2](https://doi.org/10.1007/s10801-014-0514-9) · [Lean proof](Green33ThinFactorSymmetry.lean) · [Earlier finite cover by centers](THREE-RESIDUE-CLASSES.md)

At every sufficiently late index satisfying these two conditions there is a center \(s\) for \(A\) such that \(s-1\) reflects \(C\) and \(2s\) reflects the original \(D\). Indeed, if the centers fail to align with the carry, the displacement has order \(v\), forcing a growing overlap. At a mixed surplus \(e=ac-v\), the common difference support has at most \(1+e(e+1)\) residues. Reflection bounds the overlap at that displacement by this same number. For \(e=1\) this contradicts growth. The hypotheses of primality and one extra pair may be imposed separately at each late index. [Common differences](Green33CommonDifferenceSurplus.lean) · [Alignment](Green33ParityCenterAlignment.lean) · [Global reflection](Green33PrimeThinReflection.lean)

For every shift \(h\) at these indices, \(2A\cup(1+2(C+h))\) is again a basis exactly when \(2h=0\). Applying the finite alignment inequality twice proves necessity, since moving \(C\) by \(h\) moves its center by \(2h\). The same criterion works for already reflected layers when \(B(1+e(e+1))/v\to0\). [Finite and asymptotic slide criteria](Green33ThinParitySlides.lean) · [Earlier criteria using an approximation to a parity layer](UNIFORM-PARITY-SLIDES.md)

## Scope and verification

The pinned question asks whether bases at this limiting size exist. The estimates here constrain any such sequence at even orders. Direct finite enumeration checked 226,094 smoothed counts across 339 bases, including 5,850 missing translates with a nonempty test set. A separate enumeration checked 317,815 offsets across 36,001 normalized even-order bases, including 171,152 offsets above the finite threshold. The Lean 4.33.1 replay starts at **Green33ThinParitySlides** and covers 42 notebook modules. The 15 new files contain 37 axiom reports. Codex assisted with the formalization. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Replay](../README.md#replay)
