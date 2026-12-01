# Cubic fractions at line cap three

**No power of the rich-pair density is a uniform lower bound for the cubic fraction in Green 69, even when no four points are collinear.** For every real exponent \(e\), positive constant \(a\), and size threshold \(N\), there are \(0<\delta\le1\) and a real planar set \(A\) of size \(n\ge N\) with these properties.

- Every line contains at most three points of \(A\).
- At least \(\delta n^2\) ordered pairs of distinct points determine a line containing a third point of \(A\).
- Every nonzero real polynomial of total degree at most three vanishes at fewer than \(a\delta^e n\) points of \(A\).

Green asks whether *some* positive fraction \(c(k,\delta)\) works for each fixed \(k,\delta\). The density in these examples goes to zero. The original fixed-density question and the ten-point Elekes–Szabó variant remain open here. [Pinned definitions and statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/69.lean) · [Green, problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.69) · [Elekes and Szabó, *On Triple Lines and Cubic Curves*](https://arxiv.org/abs/1302.5777)

## Finite family

For every integer \(r\ge5\) there is such a line-cap-three set with
\[
 2^{r(r-5)}\le n\le 2^{r(r+1)},\qquad
 n^2\le 2^{12r}\,\mathrm{numPairsWithThird}(A),\qquad
 |S|\le 2^{8r}\quad(S\subseteq A\text{ on a cubic}).
\]
Thus at \(\delta=2^{-12r}\), any admissible \(c(3,\delta)\) is at most \(2^{13r-r^2}\). At these densities even a reducible cubic can capture only a subpolynomial number of points as \(r\) grows.

Start with the integer box \(\{0,\ldots,m-1\}^r\). An ordered pair has integral midpoint precisely when its coordinates match in parity. There are \(\lceil m^2/2\rceil^r\) such pairs, including coincident box endpoints. Place the first endpoint, midpoint and last endpoint at heights \(0,1,2\). All three lifted points are distinct, even when the original box endpoints coincide. Divide the codes into classes according to the three squared Euclidean norms in the box. There are at most \((rm^2+1)^3\) classes. Choose a largest class and take the corresponding squared-norm level in each of the three layers. Every transverse line has at most three intersection points, and each line within a layer meets its sphere in at most two.

One generic projection to the plane preserves these incidences and controls the cubic sections at the same time. Homogenize each lattice point by adjoining a first coordinate equal to one. Ten linearly independent lifts can be sent to any ten planar points by an affine map. In particular they can be sent to points where the ten-dimensional space of cubics has an invertible evaluation matrix. Each resulting determinant is a nonzero polynomial in the projection coefficients. Simultaneously avoid their zero sets, the analogous degree-one determinants and the pair-collision conditions. Every cubic section then has original affine dimension at most eight and contains at most \(m^8\) grid points. The last estimate follows by slicing in a nonconstant coordinate and inducting on dimension. Choose \(m=2^r\) for the displayed bounds.

The sphere and generic-projection method for many collinear tuples comes from Solymosi and Stojaković. Their theorem bounds the number of lines containing \(k\) points with no \(k+1\) collinear. The existing Erdős 588 formalization and its shorter proposed proof also use layered lattice spheres. The extra degree-three evaluation tests here control all cubic sections of the *same* projected configuration. Green’s separate comment after problem 71 asks about a bounded number of points on each cubic for configurations with many collinear **four**-tuples. [Solymosi and Stojaković, *Many collinear k-tuples with no k+1 collinear points*](https://people.dmi.uns.ac.rs/~milosst/collinear.pdf) · [Erdős 588 formalization](https://github.com/lefttosolve2/open-math-agents/pull/1641) · [Shorter proposed formalization](https://github.com/lefttosolve2/open-math-agents/pull/156824) · [Green, problems 69–71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.69)

## Lean verification

`Green69LayeredOrchardWitness.witness` gives the finite norm-class estimate for arbitrary \(m\ge3\) and \(r\). `Green69FixedCapPowerObstruction.dyadic` gives the displayed family. `no_real_power` has the original ordered-pair, line-cap and cubic predicates and allows arbitrarily large sets.

From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Green69FixedCapPowerObstruction)` in the documented pinned environment. Lean 4.33.1 rebuilt and independently kernel-replayed eleven modules. All 87 named axiom reports used axioms among `propext`, `Classical.choice` and `Quot.sound`. The separate host comparison checked the three definitions and the full Green 69 statement by definitional equality. The source inventory covered 282 pinned upstream sources and 1,410 object components. Replay SHA-256 `4d099bae953f0a708593dd70df9467d7cfe80be7e15bd300244fb4b1debffd48`.
