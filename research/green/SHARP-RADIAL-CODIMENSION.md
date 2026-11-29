# Sharp near-half codimension for symmetric cube sets

Fix \(C>0\) and let \(A\subseteq\mathbb F_2^n\) range over sets invariant under every permutation of the coordinates. The smallest integer \(b\) such that, for all sufficiently large \(n\), every \(A\) of density greater than \(1/2-C/\sqrt n\) has an affine subspace of codimension at most \(b\) in \(A+A\) is
\[
b=\lfloor C\sqrt{2\pi}\rfloor+1.
\]
The strict density inequality gives the extra unit even when \(C\sqrt{2\pi}\) is an integer. The lower bound uses Hamming balls and the strict Wallis inequality. The upper bound closes the odd-dimensional gap between consecutive even-weight thresholds. [Exact equivalence](sharp-radial-codimension/Green51ExactRadialCodimension.lean) · [Critical ball examples](HAMMING-CRITICAL-COEFFICIENTS.md) · [Forbidden-layer capacities](SYMMETRIC-FORBIDDEN-LAYERS.md)

## The two steps in an odd cube

Write \(B_n(s)=\sum_{i<s}\binom ni\), \(n=2m+1\), and \(s=m-u-1\). Suppose \(8(u+2)^2\le n\) and \(3u+3\le s\). The minimum, over symmetric inputs of size at least \(k\), of the largest affine dimension in their double is given by the following two steps. [Finite minima with witnesses](sharp-radial-codimension/Green51RadialIntermediateRanks.lean)

| Size budget | Guaranteed dimension | Attaining input |
| --- | --- | --- |
| \(2B_{2m}(s)<k\le B_n(s+1)\) | \(2s\) | Radius-\(s\) ball |
| \(B_n(s+1)<k\le2B_{2m}(s+1)\) | \(2s+1\) | Weights of parity \(s\) through \(s\), together with their antipodes |

Above \(B_n(s+1)\), a symmetric input missing distance \(2s+2\) from its double must occupy both weights \(s\) and \(n-s\). This pair supplies every odd weight complementary to an even weight through \(2s\). An even-weight subspace on \(2s+1\) coordinates then extends by the all-ones vector. In the extremizing construction, restricting an affine subspace to one parity costs at most one dimension. After an antipodal translation if necessary, this slice sits in the ball of radius \(2s\). [Forced terminal layers](sharp-radial-codimension/Green51TerminalLayerPair.lean) · [Flat extension](sharp-radial-codimension/Green51OddCentralStaircase.lean) · [Matching upper bound](sharp-radial-codimension/Green51FoldedBallDimension.lean)

In dimension 33 the transition from dimension 30 to 31 occurs at \(k=3{,}128{,}164{,}187\). Dimension 31 persists through \(k=3{,}693{,}886{,}906\). An independent weighted bipartite flow computed the maximum size when one terminal layer is removed at all 296 qualifying parameter pairs through dimension 255.

The original problem permits arbitrary subsets. Kohlmeyer and Kruer prove a quadratic upper bound for its codimension as a function of \(C\). The formula here determines the exact value in the symmetric class. [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ExactRadialCodimension` in the pinned Formal Conjectures Lake environment.
