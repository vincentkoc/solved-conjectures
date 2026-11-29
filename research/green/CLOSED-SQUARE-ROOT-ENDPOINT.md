# The closed square-root endpoint in Green 51

For every $n\ge4$, the largest affine dimension guaranteed in a binary double at the endpoint density is
$$
F\!\left(n,\frac12-\frac{\sqrt{3/(4\pi)}}{\sqrt n}\right)=n-2.
$$
The lower bound is a linear subspace, and the Hamming ball gives the upper bound on the affine guarantee. Together with the [strict coefficient interval](FIXED-SUPERCRITICAL-DENSITY.md), this gives exact dimension $n-2$ for each fixed $1/\sqrt{2\pi}<c\le\sqrt{3/(4\pi)}$ and all sufficiently large $n$ at density $1/2-c/\sqrt n$. A [six-point matching bound](SIX-POINT-CIRCUIT-BOUND.md) extends the eventual conclusion to $2\pi c^2<3/2+1/86430$ throughout the supercritical range. The full range of coefficients giving codimension two remains open. [Endpoint theorem](Green51EndpointCoefficient.lean) · [Pinned question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

## A missing pair of coordinates at equality

Let $D\subseteq\mathbb F_2^n$ have odd girth at least $g\ge5$. If $2n\le3(g-1)$, two linear functionals have a common kernel disjoint from $D$. The restriction $g\ge5$ matters at equality. All seven nonzero vectors of $\mathbb F_2^3$ have odd girth three and meet every kernel of codimension at most two. [Closed rank bound](Green51ClosedCircuitRank.lean)

Take a shortest odd circuit $C$ in $D$ when one exists. Write each direction $i$ as a sum of circuit coordinates $S_i\subseteq C$ and extra basis directions $Q_i\subseteq Z$, choosing odd total length. With $e=|Z|$, the earlier argument leaves the case $|C|=2e+1$. Suppose that every pair in $C$ occurs together in some $S_i$. A row containing three coordinates would cover those three with one direction and permit the others to be paired off. At most $e$ directions would then cover $2e+1$ coordinates, contradicting the union bound $|\bigcup_{i\in T}S_i|\le |T|+e$. Thus each pair is itself a row. [Pairing and tight subfamilies](Green51TightCircuitFamilies.lean) · [Underlying union bound](Green51CircuitUnionBudget.lean)

Fix a pair row $S_i$ and leave out one further coordinate. The other $2e-2$ coordinates can be paired off, so at most $e$ rows cover $2e$ coordinates. This forces equality in the averaged support bound. Every subfamily must then attain equality, since every term of the average came from an inequality in the same direction. For the singleton row this says $2=1+|Q_i|$. Associate its unique extra coordinate to the pair. Two disjoint pairs cannot share an extra coordinate, since their combined circuit support has size four and their union bound would be three.

The pairs assigned to a given extra coordinate form an intersecting family. The Erdős–Ko–Rado theorem bounds each family by $|C|-1$ because $|C|\ge5$. Hence $e$ families cover at most $e(|C|-1)$ pairs, fewer than $\binom{|C|}{2}=e|C|$. The resulting missing pair gives two functionals avoiding simultaneous zero. This uses the pinned Mathlib proof of the classical bound. [Intersecting-pair argument](Green51IntersectingCircuitPairs.lean) · [Coordinate functionals](Green51BoundaryCoordinates.lean) · [Erdős, Ko and Rado](https://doi.org/10.1093/qmath/12.1.313) · [Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean)

## From odd girth to the endpoint

Write $h_j=1/2-a_{\lfloor j/2\rfloor}$, where $a_k=\binom{2k}{k}/(2\cdot4^k)$. For $s\ge1$, $n\ge2$ and $n\le3s+3$, the density interval $h_{2s}<\alpha\le h_n$ gives exact dimension $n-2$. Apply this with $s=\lfloor(n-1)/3\rfloor$. The fractional shift $2s+2/3$ matters when $n\equiv1\pmod3$. [Finite density interval](Green51ClosedRankInterval.lean)

For $k\ge1$ the corrected Wallis products $W_k(2k+1)/(2k+2/3)$ increase strictly to $\pi/2$. Substitution in $a_k^2(2k+1)W_k=1/4$ gives $2\pi(2k+2/3)a_k^2>1$. Since $3s+1\le n$, the endpoint density lies strictly above $h_{2s}$. The upper estimate for the central binomial layer puts it below $h_n$. [Fractional Wallis inequality](Green51FractionalWallis.lean) · [Original Wallis identity and upper estimate](Green51CosetThreshold.lean)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51EndpointCoefficient` from the pinned Formal Conjectures checkout.
