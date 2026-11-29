# Square-root deficit and dilation stability in finite abelian groups

Let \(D+D=G\) for a finite abelian group of order \(q\), allowing equal summands. At every sufficiently large budget \(k\equiv1\bmod3\), \(|D|\le k\) implies
\[
\max(k^2-2q,0)+6\ \ge\ \sqrt{k}/10^5.
\]
The threshold and coefficient are independent of the group and its rank. Adjoining zero to a connection set gives the same assertion at \(k=d+1\) for every diameter-two abelian Cayley graph with at most \(d\) generators, \(3\mid d\), including directed generators. The cyclic specialization has the exact covering hypothesis in Green 33. The additive discrepancy is compatible with \(k/\sqrt q\to\sqrt2\). [Ordinary bases](Green33AbelianQuadraticDeficit.lean) · [Budgets and graphs](Green33SquareDeficitOrders.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## Counting distinct doubled inputs

Write \(k=|D|\), \(H=\max(k^2-2q,0)\), \(T=|G[2]|\), and \(f(z)=\#\{(x,y)\in D^2:x+2y=z\}\). Uniform reflection supplies \(D=c-D\) in the small-deficit case. If \(m_x=\#\{y\in D:2y=x\}\), counting ordered equal doubles gives
\[
\sum_xm_x^2=\sum_{t\in G[2]}\#\{(a,b)\in D^2:a-b=t\}\ \le k+2T+H+4.
\]
In particular the Cauchy–Schwarz coefficient for the actual multiplicities is close to \(k\) when \(T+H=o(k)\). Counting the distinct doubled inputs in an affine row gives at most \(31k/32\) when \(k\ge64(H+6)\) and tripling is nonzero. Groups killed by three use the character trace bound. [Collision energy](Green33CollisionDifferenceBudget.lean) · [Affine chains](Green33DistinctAffineChains.lean) · [Ternary case](Green33TernaryBasisGap.lean)

For \(a_z=|f(z)-2|\), the residue law bounds \(\sum a_z\) in the singular class. The centered second moment is at least \((k-2)^2-2((T+1)(H+4)+Tk)\). Applying weighted Cauchy–Schwarz with weights \(m_x\) bounds \((\sum a_z f(z))^2\) by the row-incidence energy. Its diagonal coefficient uses distinct inputs, and its off-diagonal terms use the total positive difference surplus. The torsion bound \(T\le(H+6)^2\) now gives a contradiction for \(k>10^{10}(H+6)^2\). The proof retains explicit constants without optimizing them. [Variance](Green33ArbitraryDoublingVariance.lean) · [Weighted inequality](Green33ActualDilationWeights.lean) · [Numerical separation](Green33SquareBudgetSeparation.lean)

## The complementary size classes

Let group orders grow, allow both the group and its rank to vary, and assume \((H+6)^2/k\to0\). Put \(r=2k\bmod3\). Eventually \(r\in\{0,1\}\); outside \(o(q)\) sites, \(f\) equals \(r\) or \(r+3\). The upper set \(U=\{z:f(z)=r+3\}\) has density \((2-r)/3+o(1)\), and
\[
\sup_{v\ne0}\left|\frac{|U\cap(U-v)|}{q}-\left(\frac{2-r}{3}\right)^2\right|\longrightarrow0.
\]
The classes may alternate. For a reflected cover the error in the shifted correlation of \(f\), relative to \(2k^2+\mathbf1_{v=0}k^2\), is at most \((k+H+4)(5T+2(H+4))\). Summing the positive surplus over each entire doubling fibre avoids a multiplicative loss \(TH\) in the coefficient of \(k\). [Shifted correlation](Green33UniformAbelianCorrelation.lean) · [Finite stability bounds](Green33SquareWindowProfile.lean) · [Varying groups and uniform limit](Green33AbelianSquareWindow.lean)

The group-ring approach is related to work of Leung and Zhou on radius-two lattice tilings and to Zhang and Ge on linear diameter-perfect Lee codes. He and Zhou study diameter-two abelian Cayley graphs of defect one. Those settings supply context for the dilation identities. The present inequalities concern growing additive deficit for ordinary bases. The earlier notebook bounds give a cube-root deficit for cyclic groups and a sixth-root deficit in arbitrary finite abelian groups. [Leung–Zhou](https://arxiv.org/abs/1808.08520) · [Zhang–Ge](https://arxiv.org/abs/2212.12212) · [He–Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Earlier cyclic bound](DILATED-CUBIC-DEFICIT.md) · [Earlier abelian bound](Green33AbelianSixthDeficit.lean)

The focused replay starts at **Green33AbelianSquareWindow**. The Lean 4.33.1 verification covered 147 notebook modules. It freshly compiled and independently kernel-replayed 12 modules and reused 135 dependency-closed receipts. All 18 named axiom reports in the 12 new sources use only the standard axioms. Direct finite counts tested the collision and variance identities and the weighted inequalities on 290 reflected bases with centers, over cyclic and product groups, covering 4,106 rows. Codex assisted with the formalization. [Replay](../README.md#replay)
