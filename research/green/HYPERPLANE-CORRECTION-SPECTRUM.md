# The limits of the logarithmic correction for hyperplane popularity

For \(A\subseteq\mathbb F_2^n\), put \(r_A(z)=|\{x\in A:x+z\in A\}|\). Let \(G_n\) be the largest integer such that every \(A\) of density at least \(1/2\) has a linear subspace of codimension at most one on which \(r_A\ge G_n\). The first-order asymptotic is \(G_n\sim 2^n/(2n)\). To measure the next term, put
\[
  K_n=\frac{n-2^n/(2G_n)}{\lfloor\log_2n\rfloor}.
\]
The set of subsequential limits of \(K_n\) is exactly \([1,2]\). In particular \(K_{2^d+d}\to 1\) and \(K_{3\cdot2^d}\to2\). These conclusions concern ordered representation counts in a linear hyperplane of the original binary group. [Correction spectrum](hyperplane-correction-spectrum/Green51HyperplaneCorrectionSpectrum.lean) · [Endpoint sequences](hyperplane-correction-spectrum/Green51SecondaryOscillation.lean) · [First-order theorem](ALL-DIMENSION-POPULARITY.md)

The estimate at \(n=3\cdot 2^d\) holds in finite dimensions. For \(d\ge16\), put \(T=2d-\lceil\log_2(64(d+1))\rceil\). Every \(A\) of density at least \(1/2\) admits a subspace of codimension at most one such that \(2(n+1-T)r_A(z)>2^n\) throughout that subspace. At \(n=2^d+d\) the earlier addressing example gives the opposite endpoint. [Finite estimate](hyperplane-correction-spectrum/Green51TriplePowerHyperplanes.lean) · [Addressing estimate](hyperplane-correction-spectrum/Green51HyperplaneSecondaryBounds.lean)

The proof takes a shortest odd circuit in the set of directions with few representations. Write \(g=h+1\) for the circuit size. Its span has \(S=2^h\) points, with \(Q=2^{n-h}\) translates. On each translate, the Fourier expansion singles out a circuit direction. If \(B_i\) translates choose direction \(i\) and each direction has at most \(L\) equal-colour incidences on the whole cube, then
\[
 S\sum_i |g B_i-Q|\le 5g(gL-QS).
\]
For \(n=3\cdot 2^d\), the fact that no power of two is divisible by three forces a gap in these integer counts. Lifting \(A\) to a cylinder gives \(G_{n+1}\le2G_n\). The numerator of \(K_n\) can therefore increase by at most one per step. First passages between the two endpoint sequences give every intermediate limit. [Integer counts](hyperplane-correction-spectrum/Green51CircuitLoadDiscrepancy.lean) · [Arithmetic exclusion](hyperplane-correction-spectrum/Green51TernaryDimensionExclusion.lean) · [Cylinder lift](hyperplane-correction-spectrum/Green51HyperplaneCylinderLift.lean)

The original statement asks for affine subspaces in sumsets as the density varies. The result here fixes density \(1/2\) and codimension one and measures the number of representations at every point. [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean) · [Earlier hyperplane bound](POPULAR-HYPERPLANE-LOGARITHM.md)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51HyperplaneCorrectionSpectrum` from the pinned Formal Conjectures environment.
