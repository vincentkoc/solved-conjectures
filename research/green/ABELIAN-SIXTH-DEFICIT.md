# A growing deficit in arbitrary finite abelian groups

Let \(D+D=G\) in a finite abelian group, write \(k=|D|\), and set \(H=\max(k^2-2|G|,0)\). For every sufficiently large \(k\equiv1\pmod3\), the proof gives
\[
 k\le 16{,}000(H+6)^6.
\]
The threshold works simultaneously for groups of every rank and every order. At odd orders it gives \(k\le20{,}000(H+6)^3\). In a group killed by three it gives \(k<100(H+6)^2\) at every sufficiently large basis size, across all three congruence classes. [Abelian and odd-order statements](Green33AbelianSixthDeficit.lean) · [Exponent-three statement](Green33TernaryBasisGap.lean)

The first estimate also holds when \(k\equiv1\pmod3\) is an upper bound for the basis size. Consequently a diameter-two abelian Cayley graph of sufficiently large degree budget \(d\equiv0\pmod3\) satisfies \(d+1\le16{,}000(\max((d+1)^2-2|G|,0)+6)^6\). The Lean hypothesis says that every vertex is a sum of two elements from the connection set with zero adjoined. It also covers directed connection sets. At even budgets divisible by six this forces an unbounded additive gap below the abelian Cayley Moore bound \(d^2/2+d+1\). Green's cyclic existence question concerns the leading coefficient and remains open. The earlier notebook has a stronger cubic estimate for cyclic groups. [Budgets and connection sets](Green33AbelianDeficitOrders.lean) · [Cyclic cubic estimate](DILATED-CUBIC-DEFICIT.md) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

## Why the tripling kernel can be arbitrarily large

Let \(T\) bound the number of preimages under doubling and let \(d=H+6\). The intermediate bound at \(k\equiv1\pmod3\) is
\[
 k\le10{,}000(T+1)d^3\quad\text{or}\quad k\le16{,}000(T+1)^2d^2.
\]
In the reflected regime one can take \(T=|G[2]|\), with \(T+1\le d^2\). Odd orders have \(T=1\). [Fiber-dependent estimate](Green33AbelianSingularFibers.lean) · [Two-torsion bound](Green33AbelianTorsionObstruction.lean)

Write \(F(z)=\#\{(a,b)\in D^2:a+2b=z\}\). Suppose some \(u\) satisfies \(3u\ne0\). For \(B_z=\{y\in D:3y=z\}\), the group fiber over \(2z\) and its translate by \(u\) are disjoint. Every sum outside the first fiber uses at least one label outside \(B_z\), giving \(|G|\le2k(k-|B_z|)\). Under \(y\mapsto z-2y\), a chain of length two either reaches an exceptional doubled target or has a fixed point in \(B_z\). This bounds
\[
 F(z)\le T(k-F(z))+|B_z|+T(H+5).
\]
When \(k\ge64(T+1)d\), it forces every \(|F(z)-2|\) below \(k\) by at least \(k/(16(T+1))\). [Fiber size inside the basis](Green33TriplingFiberLabels.lean) · [Chain count](Green33LocalizedDilatedChains.lean) · [Peak gap](Green33ProperTriplingPeak.lean)

With \(a(z)=|F(z)-2|\), the third-power calculation gives \(\sum a\le5kd\), \(\sum a^2\ge k^2-8(T+1)kd\), and \(a(x)a(y)\le50(T+1)kd\) for distinct sites. Multiplying the energy away from the largest site by its value uses the pair bound at each remaining site. Splitting according to whether the largest value exceeds \(k/2\) yields the two alternatives above. [Energy at arbitrary torsion](Green33ArbitraryTorsionEnergy.lean) · [Peak estimate](Green33VariablePeakTradeoff.lean)

## The exponent-three case

Translate the reflected set to be symmetric about zero. For every character \(\chi\) set \(b_\chi=2\sum_{a\in D}\chi(a)+1\). Since \(b_\chi=3|D\cap\ker\chi|-k+1\), all these parameters are integers. At each nontrivial character, \(|b_\chi^2-(4k+1)|\le4(H+4)\). If \(k\ge100(H+6)^2\), this interval contains at most one integer square, say \(h^2\). Writing \(e=\mathbf1_{0\in D}\), the sums of \(b_\chi\) and \(b_\chi^2\) over all characters are \(|G|(2e+1)\) and \(|G|(4k+4e+1)\). [Character window](Green33TernaryCharacterWindow.lean) · [Trace identities](Green33TernaryCharacterTraces.lean)

The second trace fixes \(h^2=4k+4e-7\) and \(2|G|=k^2+2-e\). The first gives \(h\mid |G|(2e+1)-(2k+1)\). Eliminating \(k\) and \(|G|\) gives \(h\mid63\) if \(e=0\), and \(h\mid5\) if \(e=1\). In either case \(k\le1000\), contradicting the assumed deficit window. [Divisibility](Green33TernaryLockedTraces.lean) · [Integer calculation](Green33TernarySquareTrace.lean)

Leung and Zhou established the exact radius-two Lee tiling and abelian Cayley Moore obstruction. He and Zhou studied defect one. Zhang and Ge classify the related exact linear diameter-perfect Lee codes of distance six. The estimates here concern growing deficit and unrestricted ordinary bases. Van Wee gives sphere-covering bounds in \(q\)-ary and mixed Hamming spaces. These results supply context for the exponent-three case. [Leung–Zhou](https://arxiv.org/abs/1808.08520) · [He–Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Zhang–Ge](https://arxiv.org/abs/2212.12212) · [Van Wee](https://research.tue.nl/en/publications/bounds-on-packings-and-coverings-by-spheres-inq-ary-and-mixed-ham/)

Enumeration verified both traces on all 16,420 negation-invariant subsets of ternary groups of ranks one through three. Of these, 14,690 were full bases, and 29 had one nontrivial squared parameter. Across seven test groups (including cyclic, mixed, elementary two- and three-groups), 3,790 reflected bases in the singular size class supplied 58,946 checks of the localized chain inequality. The focused Lean 4.33.1 replay starts at **Green33AbelianDeficitOrders** and covers 111 notebook modules. The thirteen new files print 22 axiom reports. Codex assisted with the formalization. [Replay](../README.md#replay)
