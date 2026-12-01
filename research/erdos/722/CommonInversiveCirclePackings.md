# Circle designs with the same full point pencil

Let \(q=2^{2m+1}\), \(m\ge1\), and prescribe any one of \(q^2+1\) labels. There are \(3q(q-1)/2\) distinct labelled Steiner systems \(S(3,q+1,q^2+1)\) on those labels. Every pair shares exactly the \(q(q+1)\) blocks through the prescribed label. Each system has \(q(q^2+1)\) blocks, so the union has
\[
q(q+1)+\frac{3q(q-1)}2\,q^2(q-1)
\]
distinct blocks. At \(q=8\) this gives 84 designs with 520 blocks each, 72 shared blocks and 37,704 distinct blocks altogether. [Labelled construction and union count](Erdos722LabelledInversivePackings.lean)

For the 65-point example one can count triples in the union directly. Each of the 72 common blocks contains \(\binom93=84\) triples, and the Steiner property makes these triple sets disjoint. These 6,048 triples each occur in one distinct block of the union. Each of the other 37,632 triples occurs in 84 distinct blocks, one from each design. Enumerating the chart equations over \(\mathbb F_2[t]/(t^3+t+1)\) gives the same two counts.

The systems are copies of two classical inversive planes. The family consists of \(q(q-1)/2\) Miquelian charts and \(q(q-1)\) Suzuki–Tits charts. Their common derived affine plane gives the prescribed pencil. The result counts compatible labellings and proves disjointness of their remaining block sets. Both the block size and the ground-set size vary here. The pinned Erdős 722 asks for existence at all sufficiently large admissible orders for each fixed rank and block size. [Tits’s ovoid](https://doi.org/10.1007/BF01650065) · [Steinke on derived planes and classical charts](https://ajc.maths.uq.edu.au/pdf/79/ajc_v79_p527.pdf) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

## Which ordinary circles can coincide?

Write \(\theta(x)=x^{2^{m+1}}\), so \(\theta(\theta(x))=x^2\). Start with the two graphs \(Q(x,y)=x^2+xy+y^2\) and \(N(x,y)=x^2\theta(x)+xy+\theta(y)\). Use all changes of coordinates \((x,y)\mapsto(x,ty+ux)\), \(t\ne0\), fixing infinity. The affine lines stay the same as a collection. The quadratic charts depend on the shear through \(u^2+u+1\), which takes each of its values twice. The Suzuki–Tits charts retain the entire parameter \(u\). [Chart transport](Erdos722PulledCircleSections.lean) · [Parameter count](Erdos722ArtinSchreierChartCounts.lean)

In one vertical column an ordinary circle has equation \(\phi(y)=a y+b\), with \(\phi(y)=y^2\) or \(\phi(y)=\theta(y)\). After choosing one solution, the possible shifts are exactly the \(h\) with \(\phi(h)=a h\). Every nonzero \(a\) has a nonzero such shift, respectively \(h=a\) or \(h=a\theta(a)\). Two equal nonempty rows for a fixed operator therefore have the same slope and constant. Every row has at most two points. An ordinary circle has \(q+1\) points and thus occupies more than \(2^{m+1}\) columns. [Column counts](Erdos722FiniteCircleColumns.lean) · [Shift equations](Erdos722PairedSectionColumns.lean)

For two circles of the same type, comparing slopes on the occupied columns recovers \(t\). In the classical case the horizontal quadratic term then recovers \(u^2+u+1\). In the Suzuki–Tits case the coefficient of \(x^{2^{m+1}}\) recovers \(u\). For a mixed pair the classical shift is an affine function \(L(x)\) of nonzero slope. A shared ordinary circle would force \(\theta(L(x))=A(x)L(x)\) for another affine function \(A\) at every occupied column. The leading coefficient on the left is nonzero and the right side has degree at most two. [Classical rigidity](Erdos722ClassicalShearRigidity.lean) · [Suzuki–Tits rigidity](Erdos722SuzukiShearRigidity.lean) · [Mixed pair](Erdos722MixedShearPencils.lean)

## Replay

From the pinned Formal Conjectures Lake environment, pass `Erdos722LabelledInversivePackings` to the notebook's `scripts/replay-research`. Lean 4.33.1 independently kernel-checked 35 modules with 38 import edges. All 12 new objects matched the strict development outputs. The two inventories and axiom reports agreed for 37 source declarations, 43 compiler-generated declarations, 15 prerequisites and 15 typed scope checks, including the 65-point specialization. The new proofs use only standard axioms. The canonical source retains its placeholder in the separate comparison.