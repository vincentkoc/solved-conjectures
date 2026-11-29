# A growing deficit when the basis size is one modulo three

Let \(D\) be an ordinary cyclic two-basis of order \(q\). Write \(k=|D|\) and \(H=\max(k^2-2q,0)\). For all sufficiently large \(k\equiv1\pmod3\),

\[
k\le 10{,}000(H+6)^3.
\]

Thus \(k^2/2-q\) grows at least on the scale \(k^{1/3}\) throughout this size class. The estimate also holds when \(k\) is an upper budget on the number of summands. Adding the identity to the connection set of a diameter-two circulant gives a growing gap from the abelian Cayley Moore bound at every sufficiently large degree divisible by three. The same constant works for every finite abelian group with at most two preimages under doubling and three under tripling. This includes every group of order coprime to six, with any number of generators. [Cyclic deficit](Green33DilatedCubicDeficit.lean) · [Size budgets and connection sets](Green33DilatedBudgetOrders.lean) · [Graham–Sloane orders](MAXIMAL-ORDERS.md)

Green asks for ordinary cyclic bases with \(k/\sqrt q\) arbitrarily close to \(\sqrt2\) at arbitrarily large orders. A cube-root deficit is compatible with that limit. The proof uses the literal coverage hypothesis \(D+D=\mathbb Z/q\mathbb Z\) and permits either parity of the order. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)

## Where the deficit comes from

Put \(F(z)=\#\{(x,y)\in D^2:x+2y=z\}\). The second input retains its label, including when doubling identifies distinct elements. An earlier notebook theorem supplies a reflection center \(c\) when \(k\) is sufficiently large and \(4H+1\le k\). For a reflected basis and every shift \(v\),

\[
\left|\sum_z F(z+v)F(z)-(2+\mathbf1_{v=0})k^2\right|\le2k(3(H+4)+5).
\]

The proof counts shifted collisions by their two input differences. The signed error in the reflected pair counts has total absolute value at most \(H+4\). A cyclic group has at most two preimages under doubling. [Collision identity](Green33DilatedEnergyIdentity.lean) · [Shifted estimate](Green33DilatedEnergyBudget.lean) · [Reflection threshold](Green33AbelianBoundedDefect.lean) · [Signed error](Green33CoreSignedError.lean)

In characteristic three, cubing the group-algebra mask leaves the tripled labels. This gives \(F(z)\equiv 2k\pmod3\) away from at most \(k(H+6)\) sites. Leung and Zhou used this congruence and the dilated-count histogram for exact radius-two Lee tilings. Their equation (9), Proposition 3.3 and Lemmas 3.4–3.5 are the source of the modulo-three method. Zhang and Ge give the directly corresponding group-ring identity at the sharp order \(q=2m^2+1,\ k=2m\) in Theorem 2.6. They classify linear diameter-perfect distance-six Lee codes for \(m\ge3\), leaving \(m=3,11\); their order-243 construction uses the additive group of \(\mathbb F_{3^5}\). Their Section 3 studies the same doubled-label counts at exact equality. Here the error may grow, and the estimates include cyclic orders away from equality and every nonzero shift. He and Zhou treat abelian Cayley graphs of diameter two and defect one. [Leung and Zhou](https://arxiv.org/pdf/1808.08520) · [Zhang and Ge, Theorem 2.6 and Section 3](https://arxiv.org/pdf/2212.12212) · [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Frobenius calculation](Green33DilatedFrobenius.lean) · [Exception count](Green33DilatedResidueBudget.lean)

For \(k\equiv1\pmod3\), put \(a_z=|F(z)-2|\) and \(W=k(H+6)\). Then \(\sum a_z\le5W\), \(\sum a_z^2\ge k^2-8W\), and \(a_xa_y\le50W\) whenever \(x\ne y\). If \(a_{z_0}=P=\max a_z\), the last estimate gives \(P\sum_{z\ne z_0}a_z^2\le50W\sum a_z\). [Singular-class estimates](Green33DilatedSingularEnergy.lean) · [Peak inequality](Green33DilatedPeakTradeoff.lean)

There is also an independent bound on every peak. Fix \(z\) and put \(f(y)=z-2y\). Whenever \(y,f(y),f^2(y)\in D\), the identity \(2y=f(y)+f^2(y)\) gives a second pair at the diagonal target unless \(3y=z\). There are at most three fixed inputs and at most two inputs per doubled target. Counting these chains yields \(3F(z)\le2k+2H+13\). Together the peak, energy and mass bounds give the cubic estimate. [Affine chains](Green33DilatedChains.lean) · [Deficit theorem](Green33DilatedCubicDeficit.lean)

## The dilated counts in each size class

Suppose \(q\to\infty\) and \(H=o(k)\). For \(r=2k\bmod3\in\{0,1\}\), put \(p=(2-r)/3\). In each fixed class the fraction of residues with \(F=r+3\) approaches \(p\), and the fraction with \(F=r\) approaches \(1-p\). The set \(U=\{z:F(z)=r+3\}\) satisfies
\[
|U\cap(U-v)|/q=p^2+o(1)
\]
uniformly over every nonzero shift, even when the size alternates between the regular classes. The respective two-point densities are \(4/9\) at \(k\equiv0\) and \(1/9\) at \(k\equiv2\). Every peak is \(o(k)\) in these classes. If \((H+6)^3=o(k)\), the cube-root obstruction rules out the third class altogether, so the uniform pair law applies without any size-congruence assumption. [Histogram](Green33DilatedFrequencies.lean) · [Pair counts](Green33DilatedShiftFrequencies.lean) · [Peak upper bound](Green33DilatedPeakClasses.lean)

For \(k\equiv1\), the density of \(F=2\) tends to one, but for every fixed \(b<1/4\), eventually \((H+6)\max F>bk\). The cubic deficit restricts how slowly \(H\) may grow in this case. [Spike frequency](Green33OrdinaryDilatedSpikes.lean) · [Peak lower bound](Green33DilatedPeakFloor.lean)

Direct enumeration checked 4,958 reflected basis/center instances at orders 2 through 28, with \(k^2\le2q+40\) and center zero or one. It checked 105,542 shifted correlations and 99,236 upper-atom pair counts in the regular classes. The focused Lean 4.33.1 replay starts at **Green33DilatedBudgetOrders** and covers 95 notebook modules. The 22 proof files print 39 axiom reports. Codex assisted with the formalization. [Replay](../README.md#replay)
