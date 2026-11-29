# A finite order bound for ordinary abelian two-bases

For every integer \(m\ge3\), every finite abelian group \(G\), and every ordinary two-basis \(D\subseteq G\) with \(|D|\le 2m+1\),
\[
                 |G|\le 2m(m+1)-1.
\]
Equal summands are allowed. A directed or undirected abelian Cayley graph of diameter at most two and degree budget \(2m\) therefore has order at least two below the radius-two abelian Moore bound. Adjoining zero to the connection set gives the ordinary basis. Dimensions one and two attain their Moore orders in cyclic groups of orders five and thirteen, using generators \(\{\pm1\}\) and \(\{\pm1,\pm5\}\). [Order and degree theorems](Green33FiniteMooreOrders.lean)

Leung and Zhou proved that an inverse-closed basis cannot attain the Moore order in dimension at least three. We formalize that finite abelian assertion and combine it with the notebook's defect-one classification and reflection theorem. The latter applies to arbitrary ordinary bases and directed connection sets. It supplies the adjacent excluded order \(2m(m+1)\). [Leung and Zhou, JCTA 171 (2020)](https://doi.org/10.1016/j.jcta.2019.105157) · [He and Zhou on defect one](https://doi.org/10.1007/s10801-023-01241-7) · [Finite defect-one classification](DEFECT-ONE-CLASSIFICATION.md)

## The radius-two argument

Let \(k=2m+1\) and \(2|G|=k^2+1\). A putative centered witness is an inverse-closed set \(D\) of \(k\) labels containing zero. Every nonzero element has one unordered representation. Put \(f(z)=\#\{(x,y)\in D^2:x+2y=z\}\) and define \(g(z)\) using \(x+4y=z\). Taking the inner product of the difference multiplicities before and after dilation gives
\[
 \sum f^2=3k^2-4k+2,\qquad \sum g^2\le3k^2-3k+1 .
\]
Both counts have mass \(k^2\). The identity at the first dilation uses \(D\cap2D=\{0\}\). Opposite translates give \(2 f(z)\le k+2\) for \(z\ne0\). [Geometry](Green33MooreLeeGeometry.lean) · [Moments](Green33MooreLeeMoments.lean) · [Reflected translates](Green33MooreReflectedCap.lean)

The congruences retain every exceptional site. For \(u=\mathbf1_D\), \(v=\mathbf1_{3D}\), and \(h(z)=\#\{x\in D:5x=z\}\),
\[
  f\equiv 2k+(k-1)u-v\pmod3,\qquad
  g+h\equiv 2k^3-4mf+2mku\pmod5 .
\]
Multiplication by three is invertible. The fifth-power correction has mass \(k\) even at orders divisible by five. The congruences, second moments, and quadratic residue bound also occur in Chen, Huang and Luo's Lemmas 4.4–4.7 for arbitrary centre sets. The Lean proof establishes their finite abelian counterparts at radius two. [Coefficient proofs](Green33MooreLeeCongruences.lean) · [Chen, Huang and Luo, §4](https://arxiv.org/html/2610.34291v1#S4)

For \(3\nmid m\), let \(r=0\) when \(m\equiv1\bmod3\) and \(r=1\) otherwise. The second moment attains the lower bound for \((f-r)(f-r-3)\). Away from \(D\cup3D\), every value is \(r\) or \(r+3\). The value is one at zero, two on \(D\setminus\{0\}\), and \(2+r\) on \(3D\setminus\{0\}\). These classes and the total mass determine the sum of any statistic of \((f,u)\). At the least residue \(B\) of \(g+h\bmod5\), the inequalities \(B\le g+h\) and \(g(5-g)\le B(5-B)+4h\) rule out all eight classes coprime to 15. [Exact layers](Green33MooreLeeLayers.lean) · [Integer certificate](Green33MooreFiniteCertificate.lean) · [Regular case](Green33MooreRegularExclusion.lean)

For \(3\mid m\), the reflected-translate bound limits the second moment of the nonnegative surplus \(f+v-2\). For \(5\mid m\), a single surplus peak forces a forbidden multiplier. At dimension five the eleven labels have total surplus ten. Without such a peak the centered second moment would be at most 61, while the lower bound is 81. [Third-power case](Green33MooreThirdExclusion.lean) · [Fifth-power case](Green33MooreFifthExclusion.lean)

## Scope and verification

Green 33 asks for ordinary cyclic bases of normalized size tending to \(\sqrt2\) along unbounded orders. The finite theorem excludes the two largest candidate orders for each odd budget \(2m+1\). This gap is compatible with Green's requested limit. Earlier notebook results give a larger gap for sufficiently large budgets. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Eventual three-order gap](ODD-BUDGET-THREE-ORDER-GAP.md)

The focused Lean 4.33.1 verification at `Green33FiniteMooreOrders` covers 158 notebook modules. It freshly compiled and independently kernel-checked 27 modules, including all ten new proof files, and reused 131 dependency-closed verification receipts. The 20 named axiom reports in the new files use only `propext`, `Classical.choice`, and `Quot.sound`. A direct comparison checks the pinned Green 33 declaration and instantiates the two order bounds in its cyclic group. Codex assisted with the formalization and verification. [Replay instructions](../README.md#replay)
