# How much two omitted residue classes cost

Let \(S\subset\mathbb Z/M\) have \(2\le s=|S|\le M-2\), put \(r=\min(s,M-s)\), and set \(F=25sr\). If an ordinary basis \(A+A=\mathbb Z/(MP)\) reduces into \(S\) modulo \(M\), then for every positive cofactor \(P\),
\[
 |A|+\frac{s}{2}\ \ge\
 \sqrt{\frac{2s(M-1)F}{(s-1)F-1}}\,\sqrt P.
\]
The coefficient strictly exceeds the earlier \(\sqrt{2s(M-1)/(s-1)}\). The earlier compactness proof supplied a positive gap for each fixed support. This estimate gives a formula when both the support and modulus vary. The factor \(s/2\) accounts for diagonal representations in an ordinary basis. The same bound applies to a homomorphism from a finite abelian group into \(\mathbb Z/M\) with at least \(P\) elements in each fiber. [Finite basis bounds](Green33QuantitativeBasisCost.lean) · [Earlier qualitative gap](OMITTED-QUOTIENT-CLASS-COST.md)

The real inequality behind the bound allows signed weights and arbitrary real floors. Write \(C_z=\sum_x w_xw_{z-x}\), \(W=\sum_x w_x\), and suppose \(w\) vanishes off \(S\) and \(C_z\ge t\) everywhere. Then
\[
 W^2\le F\big((s-1)W^2-s(M-1)t\big).
\]
In the ordered-pair relaxation for cyclic bases, the weights are nonnegative and \(t=2\). [Homogeneous inequality](Green33QuantitativeSupportGap.lean) · [Quotient capacities](Green33QuotientSupportTransfer.lean)

## Two omitted classes

For \(M\ge5\) and \(s=M-2\), write \(V\) for the infimum of \(W^2/M\) over nonnegative weights supported in \(S\) with \(C_z\ge2\). Uniformly in the two missing residues,
\[
 2+\frac{4}{M(M-3)}+\frac{1}{25(M-2)(M-3)}
 \ \le V\le\
 2+\frac{8}{M(M-4)}.
\]
The lower bound holds for every feasible profile, including signed ones. The upper bound is realized as a trial value by the constant \(\sqrt{2/(M-4)}\) on \(S\), since each \(z\) has at least \(M-4\) ordered pairs in \(S^2\). Thus \(V-2\) has order \(M^{-2}\) even when the two omitted residues move with \(M\). The upper estimate concerns the real optimization problem. Actual bases are covered by the finite lower bound above. [Two-hole estimates and witness](Green33TwoHoleProfileWitness.lean)

When \(M\) is even, two antipodal holes attain the upper value exactly in the real program. More generally, let \(\pi:G\twoheadrightarrow\mathbb Z/m\) have fibers of size \(P\), and let \(T\subseteq\mathbb Z/m\). A squared mass \(P v\) occurs on \(\pi^{-1}(T)\) if and only if \(v\) occurs on \(T\). Summing a feasible profile over each fiber and dividing by \(\sqrt P\) gives one direction. Pulling back a quotient profile and dividing by \(\sqrt P\) gives the other. For \(T=(\mathbb Z/m)\setminus\{a\}\), the least squared mass upstairs is \(2P(m-1)^2/(m-2)\) when \(m\ge3\). Taking \(P=2\) and dividing by \(M=2m\) gives \(2+8/[M(M-4)]\). This identifies the largest possible two-hole minimum for every even \(M\ge6\). [Fiber convolution](Green33PeriodicProfileCompression.lean) · [Exact periodic spectra and antipodal minimum](Green33PeriodicProfileSpectrum.lean)

## Why the deficit stays positive

Put \(Q=\sum_xw_x^2\) and \(\delta=W^2-(M-1)t-Q\). The sum and difference convolutions have the same centered energy. The zero difference contributes \((Q-t)^2\), so the total surplus \(\sum_{z\ne c}(C_z-t)\) outside one residue \(c\) is at most \(2\delta\). This concentration estimate works on every finite abelian group. [Centered energy and concentration](Green33CenteredRowEnergy.lean)

Normalize to \(W=s\) and write \(e=w-1_S\). The deficit \(g=s(s-1)-(M-1)t\) splits as \(\delta+\sum_x e_x^2\). Since \(e\) has zero sum, convolution against \(1_S\) is minus convolution against the complementary indicator. Cauchy–Schwarz can use the smaller side of the support. If \(25rg<1\), every \(C_z\) lies within \(11/25\) of the integer \(|S\cap(z-S)|\). At \(c\) that integer must be \(s\), and at every other residue it must take a common value. [Perturbation estimate](Green33SupportMaskPerturbation.lean) · [Rounding the rows](Green33SupportRowRounding.lean)

Such an integer pattern would yield a nontrivial reversible cyclic difference set. The notebook's cyclic equality obstruction excludes it, also at even order. Johnsen's Corollary 3.7 gives the classical cyclic nonexistence result. The quantitative estimate above comes from controlling the distance to the excluded integer pattern. [Lean obstruction](Green33CyclicRowPatternExclusion.lean) · [Johnsen, *The Inverse Multiplier for Abelian Group Difference Sets*](https://doi.org/10.4153/CJM-1964-076-5)

The pinned Green 33 allows all residues, ordinary sums with repetitions, and arbitrarily large cyclic orders, with normalized cardinality approaching \(\sqrt2\). The bound here assumes a restriction on the image of the basis in a specified quotient. The unrestricted conjecture remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

A separate finite check covered 236,214 signed or nonnegative integer profiles at cyclic orders 4 through 9, plus all 15,170 two-hole masks at orders 5 through 45. An additional check compared projection and pullback on 480 profiles and tested the antipodal values in 75 cases. The focused Lean 4.33.1 target is **Green33PeriodicProfileSpectrum**. Nine freshly replayed modules contributed 34 named axiom reports. The other 33 modules and 156 reports matched a dependency-closed earlier kernel receipt. Ten further axiom reports accompanied the direct type comparison with the pinned host declaration and examples at its ordinary sum convention. All used only standard Lean axioms. Codex assisted with formalization and verification. [Replay](../README.md#replay)
