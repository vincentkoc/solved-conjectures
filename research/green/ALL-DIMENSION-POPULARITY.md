# The guaranteed hyperplane representation count in every dimension

Let \(G(n,b)\) be the largest integer \(k\) such that every half-density input \(A\subseteq\mathbb F_2^n\) admits a linear subspace \(H\) of codimension at most \(b\) with \(r_A(z)\ge k\) for every \(z\in H\). Here half density means \(|A|\ge 2^{n-1}\), and \(r_A(z)=|\{x\in A:z+x\in A\}|\). Then
\[
 \lim_{n\to\infty}\frac{nG(n,1)}{2^n}=\frac12.
\]
The limit runs over all dimensions. For every \(n\ge32\), writing \(N=2^n\),
\[
 \frac{N}{2(n+1-\lfloor\log_2n\rfloor)}
 \le G(n,1)\le
 \frac{N}{2(n-2\lceil\log_2n\rceil-1)}.
\]
The lower estimate is the preceding circuit bound. A single input of size \(N/2\) witnesses the upper estimate in each dimension. For the same input and every \(b\), every linear subspace of codimension at most \(b\) contains some \(z\) with \(2(n-2\lceil\log_2n\rceil-1)r_A(z)\le bN\). [Minimax limit](all-dimension-popularity/Green51UniformHyperplaneMinimax.lean) · [Integer estimates](all-dimension-popularity/Green51GuaranteedPopularity.lean) · [Circuit bound](POPULAR-HYPERPLANE-LOGARITHM.md)

Take \(s\) address bits and \(m=n-s\) data bits. Map the \(2^s\) addresses to the \(m\) data bits by reduction modulo \(m\). Every data bit has at most \(\lceil2^s/m\rceil\) addresses. In an arbitrary subspace of codimension at most \(b\), a pure data direction has at most \(b\) zero bits. Along that direction, twice the ordered representation count is at most \(b\lceil2^s/m\rceil2^m\). Taking \(s=2\lceil\log_2n\rceil\) supplies enough addresses to absorb the rounding error. The bound with an arbitrary choice of \(s,m\) can also be used directly. [Balanced fibres](all-dimension-popularity/Green51RoundedAddressFibres.lean) · [Rounded address witness](all-dimension-popularity/Green51RoundedAddressInputs.lean) · [All-dimension input](all-dimension-popularity/Green51AllDimensionAddressBound.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51UniformHyperplaneMinimax` in the pinned Formal Conjectures environment.
