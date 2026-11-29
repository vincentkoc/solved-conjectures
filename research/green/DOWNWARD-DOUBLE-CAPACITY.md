# Exact density thresholds for downward closed doubles

Let $A$ be a family in the binary $n$-cube. Suppose erasing any coordinates from a vector in $A+A$ leaves another member of $A+A$. Then the largest dimension of an affine subspace in $A+A$ is exactly the maximum Hamming distance between two points of $A$. The maximum is zero for the empty family. For example, every translate of a Hamming ball has the same downward closed double as the original ball. [Dimension identity](Green51DownwardDoubleGeometry.lean)

Write $B(n,r)=\sum_{j=0}^r\binom nj$. Among all such families for which the largest coset dimension is at most $s$, the greatest possible cardinality is

| Dimension bound | Greatest cardinality | Attaining family |
| --- | --- | --- |
| $s=2r<n$ | $B(n,r)$ | Radius-$r$ ball in $n$ coordinates |
| $s=2r+1<n$ | $2B(n-1,r)$ | Radius-$r$ ball in $n-1$ coordinates with one free coordinate |
| $s\ge n$ | $2^n$ | The whole cube |

Dividing by $2^n$ gives the exact threshold for every real density, including equality. In dimension eight, for example, a family of 58 points can have a downward closed double with largest coset dimension five. Every family of 59 points with this closure property has an affine flat of dimension at least six in its double. The general Green 51 guarantee also quantifies over doubles with no downward closure assumption. [Extremal cardinalities and density equivalence](Green51DownwardDoubleCapacity.lean) · [Canonical Green 51 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

For the dimension identity, a member of the double supported on $s$ coordinates supplies the whole coordinate subspace on that support. In the other direction, an affine flat of dimension $s$ contains a point of weight at least $s$. The weight of $x+y$ is the Hamming distance between $x$ and $y$. Kleitman’s diametric theorem now bounds the cardinality, and the two explicit extremal doubles are downward closed. [Coordinate supports](Green51DownwardDoubleGeometry.lean) · [Green 50 affine weight bound](Green50Sharp.lean) · [Kleitman, 1966](https://doi.org/10.1016/S0021-9800(66)80027-3)

The Lean proof of Kleitman’s theorem uses the spectral method of Huang, Klurman and Pohoata with the half-integer polynomial of Potukuchi and Bhangale. We compose the corresponding polynomial in cube adjacency with antipodal translation. Its degree bounds the distance from the antipode at which it can read a function. The Walsh signs and the inertia bound give the even case. For odd diameter, split the family by parity and delete one coordinate in each part, as in Ferdinand Ihringer’s argument in the comments to Bishnoi’s exposition. [Signs and multiplicities](Green51KleitmanSpectrum.lean) · [Adjacency operator](Green51KleitmanOperator.lean) · [Diameter theorem](Green51KleitmanDiameter.lean) · [Huang, Klurman and Pohoata](https://arxiv.org/abs/1812.05989) · [Bishnoi’s exposition and Ihringer’s parity argument](https://anuragbishnoi.wordpress.com/2019/07/27/spectral-proofs-of-theorems-on-the-boolean-hypercube/)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51DownwardDoubleCapacity` from the pinned Formal Conjectures checkout.
