# Complementary densities for affine sum multiplicity

Let \(N=2^n\). Write \(M_b(k)\) for the largest integer \(u\) such that every \(k\)-point subset \(A\) of the binary cube has a nonempty affine flat of codimension at most \(b\) on which every sum has at least \(u\) ordered representations. For every \(0\le k\le N\),
\[
M_b(k)+N=2k+M_b(N-k).
\]
Indeed, \(r_A(z)-r_{A^c}(z)=2k-N\) at every direction. The translation is independent of the set, flat and direction, so it passes through all three extremal quantifiers. [Complement identity](complementary-multiplicity/Green51ComplementaryMultiplicities.lean) · [Reflected thresholds](complementary-multiplicity/Green51ReflectedMultiplicitySteps.lean)

When \(b<n\), increasing \(k\) by one changes \(M_b(k)\) by zero or two. Exactly one of the two reflected steps from \(k\) to \(k+1\) and from \(N-k-1\) to \(N-k\) contributes two. At a nonzero direction the ordered pairs split into disjoint pairs exchanged by translation. Every eligible flat contains such a direction. The zero direction contributes \(|A|\), at least as much as any other direction. [One-point bound](complementary-multiplicity/Green51MultiplicityIncrements.lean) · [Parity](complementary-multiplicity/Green51PairedMultiplicitySteps.lean)

## Exact hyperplane threshold

For \(n\ge2\), put
\[
W_n=2^{n\bmod 2}\binom{2\lfloor n/2\rfloor}{\lfloor n/2\rfloor}.
\]
Then \(M_1(k)=0\) exactly when \(2k+W_n\le N\), and the first positive value is two. Above half density, \(M_1(k)=2k-N\) exactly when \(2k\ge N+W_n\). For general \(b<n\), positivity is equivalent to Green’s original guaranteed dimension at density \(k/N\) being at least \(n-b\). This uses the sharp ordinary hyperplane threshold of Sanders. [Ordinary dimension comparison](complementary-multiplicity/Green51PositiveAffineMultiplicity.lean) · [Middle layer](complementary-multiplicity/Green51CentralMultiplicityPlateau.lean) · [First positive value](complementary-multiplicity/Green51FirstPositiveMultiplicity.lean) · [Sanders](https://arxiv.org/abs/1003.5649)

For fixed positive \(b\), the excess \(M_b(k)-(2k-N)\) above half is uniformly at most \(8b(1+\lfloor\log_2 n\rfloor)N/n\) for all sufficiently large \(n\). The logarithmic lower bound at half persists below half with a loss of at most two per deleted point. Independent enumeration covered all 65,812 subsets in dimensions one through four. In dimension four the successive hyperplane guarantees at sizes zero through sixteen are \(0,0,0,0,0,0,2,2,4,4,6,6,8,10,12,14,16\). [Uniform estimates](complementary-multiplicity/Green51UniformMultiplicityWindow.lean.in) · [Half-density estimates and TCSlib provenance](AFFINE-SUM-MULTIPLICITY.md)

## Replay

From the pinned Formal Conjectures checkout, use the notebook and TCSlib source paths specified in the half-density proof. The ordinary middle-layer and parity results also run directly with the notebook checker.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FirstPositiveMultiplicity
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" \
  --modules Green51FirstPositiveMultiplicity Green51UniformMultiplicityWindow
```
