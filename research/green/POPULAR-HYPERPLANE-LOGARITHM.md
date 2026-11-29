# The sharp popularity threshold for a half-density hyperplane

Write \(N=2^n\) and \(r_A(z)=|\{x\in A:z+x\in A\}|\). For every \(n\ge32\) and every \(A\subseteq\mathbb F_2^n\) of size at least \(N/2\), there is a linear subspace \(H\) of codimension at most one with
\[
 2\bigl(n+1-\lfloor\log_2 n\rfloor\bigr)r_A(z)\ \ge\ N
 \qquad(z\in H).
\]
In particular, \(r_A(z)>aN/n\) throughout such a subspace for every sufficiently large \(n\) and every half-density input exactly when \(a\le1/2\). [Finite bound and leading constant](popular-hyperplane-logarithm/Green51LogarithmicHyperplane.lean)

The correction by \(\log_2 n\) also has a sharp coefficient. Fix \(b\in\mathbb R\). For every sufficiently large \(n\) and every half-density input, some \(H\) as above satisfies \(2(n-b\lfloor\log_2 n\rfloor)r_A(z)>N\) for all \(z\in H\) exactly when \(b<1\). At dimensions \(n=2^s+s\), a single input of size \(N/2\) supplies a counterexample simultaneously for all \(b\ge1\). At \(n=11\), the address construction reads one of 8 data bits. Among all 2,047 hyperplanes, its best minimum representation count is 128. [Second-order criterion](popular-hyperplane-logarithm/Green51SharpLogPopularity.lean) · [Address witness](popular-linear-scale/Green51TransportedAddresses.lean)

To see where the logarithm enters, let \(C\) be a shortest odd zero-sum circuit of directions with \(r_A(d)\le m\). Put \(g=|C|\) and \(q=2m/N\). Following the circuit from each cube point gives \(gq\ge1\). For \(f=1-2\,1_A\), a character trivial on \(d\) has Fourier coefficient bounded in absolute value by the fraction of monochromatic \(d\)-edges, at most \(q\). Every character vanishes on an odd number of the circuit elements when written as a binary linear functional. At most \(g2^{n+1-g}\) characters vanish on exactly one. Parseval and the directional correlation identity now give
\[
 3\ \le\ gq+2g\,2^{n+1-g}q^2.
\]
These two inequalities imply the finite bound. The address witnesses explain why the rank lost to \(\lfloor\log_2 n\rfloor\) matters. [Fourier inequalities](popular-hyperplane-logarithm/Green51DirectionalSignMass.lean) · [Character count](popular-hyperplane-logarithm/Green51CircuitSignPatterns.lean) · [Circuit energy](popular-hyperplane-logarithm/Green51RareCircuitEnergy.lean)

The target here fixes the input density at one half, asks for codimension one, and counts ordered representations. Sanders proved that the ordinary sumset contains a subspace of codimension at most one at density at least one half minus a term of order \(o(n^{-1/2})\). He also records Green's earlier popular-difference subspace bound at general positive density, with normalization \(r_A(z)/N>c\,\mathrm{dens}(A)^2\), and discusses Wolf's examples. [Sanders, *Green's sumset problem at density one half*](https://arxiv.org/abs/1003.5649) · [Sanders, *Popular difference sets*, Theorems 1.2 and 1.5](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf)

A direct check covered all 39,380 half-density inputs through dimension four and all 589,222 associated hyperplanes. It also recovered the optimal address minima in dimensions 3, 6 and 11, and checked the explicit logarithmic estimate for every dimension from 32 through 100,000.

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SharpLogPopularity` in the pinned Formal Conjectures Lake environment.
