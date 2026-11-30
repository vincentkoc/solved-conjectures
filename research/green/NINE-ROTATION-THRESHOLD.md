# Green 41. The exact half-width for nine rotations

The nine angles in Theorem 3.1 of Malikiosis, Matolcsi and Ruzsa cover the plane exactly for half-widths $\varepsilon\ge 2/7$. At the endpoint each of the nine rotated stripe families has a point covered by it alone. In the pinned notation this gives $\mathrm{minCopies}(\varepsilon)\le 9$ for $\varepsilon\ge 2/7$. The value of the unrestricted minimum at $2/7$ remains open in this argument. [Original construction](https://arxiv.org/pdf/1211.6138) · [Pinned Green 41](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/41.lean)

## Why the nine angles cover

Write $\omega=(-1+i\sqrt3)/2$ and $z=(1+2i\sqrt2)/3$. The unit normals are $\lambda\omega^j$ for $\lambda\in\{1,z,\bar z\}$ and $j\in\{0,1,2\}$. Projection onto each row of normals gives a triple with sum zero. Writing the three rows as $a,b,c$, the identity $3(z+\bar z)=2$ gives $3(b_j+c_j)=2a_j$ in every column.

If a point avoids all nine closed stripes at half-width $2/7$, each fractional part lies in $(2/7,5/7)$. In each row their sum is either one or two. In the first case all entries are less than $3/7$. In the second case subtract one from each entry, giving a row with sum $-1$ and all entries in $(-3/7,-2/7)$. Orient all rows by a common sign so the first row sums to one. Write $s,t\in\{-1,1\}$ for the other two sums and use primes for the oriented entries. In each column $k_j=3(b'_j+c'_j)-2a'_j$ is integral. Each entry of a row of sum $s$ is less than $s/3+2/21$. Since $a'_j>2/7$, this gives $k_j<s+t$, hence $\sum_j k_j\le3(s+t-1)$. The column identity summed over the rows gives $\sum_j k_j=3(s+t)-2$, a contradiction.

## Why a smaller width fails

At the horizontal point $X=9/7+6n$ the first three types of projection have fractional parts $2/7,5/14,3/7$. The others are $-X/6\pm (\sqrt6/3)X$. The quantity $(\sqrt6/3)X=3\sqrt6/7+2n\sqrt6$ approaches a half-integer arbitrarily closely as $n$ ranges over the integers. Both signs then approach $2/7$ modulo one. For any $\varepsilon<2/7$ one such point lies outside all nine stripe families.

At width $2/7$, the points $(0,-7/4)$ and $(-12/5,26/5)$ belong only to the stripes with normals $1$ and $z$, respectively. The proof brackets $\sqrt2,\sqrt3,\sqrt6$ by rational intervals of length $1/1000$ and checks the two sets of eight excluded projections. Rotation by $\omega$ and complex conjugation give the other seven witnesses. These also certify that the finite angle set has cardinality nine.

## Scope and prior work

Malikiosis, Matolcsi and Ruzsa proved that these angles suffice at $5/16$, and noted that the construction permits a smaller width. Their compactness argument with a different family gives a separate existence result. Manners proved existence for every positive width and Kravitz and Leng obtained an upper bound as the width tends to zero. The exact threshold and deletion statements here concern the specified nine angles. [Malikiosis–Matolcsi–Ruzsa, Sections 3–4](https://arxiv.org/pdf/1211.6138) · [Manners](https://doi.org/10.1007/s00222-014-0571-7) · [Kravitz–Leng](https://arxiv.org/abs/2510.17744)

The formal statements are `Green41NineRotationThreshold.covered_iff`, `Green41NineRotationThreshold.minCopies_le_nine` and `Green41EssentialNineRotations.deletion_fails`. The proofs identify rotation of the upstream closed stripe with distance of the normal projection to an integer. The host issue and the Left to Solve entries found in the overlap check concern the original formulation, nonemptiness and small-width growth. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1597) · [Left to Solve](https://lefttosolve.com/p/Green41.green_41)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 11 modules. The 49 named declarations matched the development axiom audit and used only axioms among `propext`, `Classical.choice` and `Quot.sound`. A separate comparison checked the pinned closed-stripe predicate, the finite rotation cover, the natural infimum, the original question, both directions of the threshold and single-angle deletion. The upstream inventory checked 282 source files and 1,410 object components. A horizontal orbit search gave distances 0.281856 and 0.285709 for samples of size 50 and 100,000 respectively. The sharp lower bound uses irrational rotation in Lean, independently of these samples.
