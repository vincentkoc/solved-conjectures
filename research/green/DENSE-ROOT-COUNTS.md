# A second root at the largest outside size

Let \(H=\mathbb F_2^{n+3}\) have order \(h=8m\). Consider rows \(B\subseteq H\) of size \(h/2\) for which \(B+B=H\setminus\{u\}\) for one nonzero \(u\). This is the largest possible row size because \(B\) and \(B+u\) are disjoint. In \(\mathbb F_2\times H\), write \(T_B\) for the square of the set with rows \(\{0\},B\). Let \(U\) count those one-hole rows and let \(N\) count the ones for which \(T_B\) has two roots in distinct translation orbits.

The conditional probability of a second orbit is
\[
  N/U=2^{-h/8+o(h)}.
\]
The two counts separately satisfy \(N=2^{3h/8+o(h)}\) and \(U=2^{h/2+o(h)}\). The Lean statements give the natural logarithms divided by \(h\), including eventual positivity. Each distinct row gives a distinct sumset. [Two actual root witnesses](dense-root-count/Green51DistinctRootOrbits.lean) · [Numerator](dense-root-count/Green51DenseRootOrbitRate.lean) · [Conditional rate](dense-root-count/Green51ConditionalRootOrbitRate.lean)

For the upper bound, let \(C,D\) be the two fibres of a root outside the maximum orbit, in increasing order of size. Their sizes have product \(4m\), and both are at least four. Three different elements of \(C\) give two differences \(v,w\). The directions \(u,v,w\) are independent, and \(D+D\) misses every nonzero direction in their span. A set of size \(d\) with this avoidance pattern occupies at most one point in each of \(m\) eight-point cosets. Its exact count is \(\binom md8^d\). Since \(4m\) is a power of two, either \(d=m\) or \(d\le m/2\). Counting the smaller fibre and the frame gives, with \(s=\lfloor\sqrt{4m}\rfloor\),
\[
 N\le (8m)^{s+5}8^m .
\]
[Forbidden directions](dense-root-count/Green51RootFibreFrames.lean) · [Exact transversal counts](dense-root-count/Green51FrameTransversalCounts.lean) · [Finite upper bound](dense-root-count/Green51DenseHalfBounds.lean)

For the lower bound, write \(H=W\times\mathbb F_2^3\), with \(|W|=m\). In each eight-point coset use a translate of \(\{0,e_1,e_2,e_3\}\), chosen by a function \(f:W\to\mathbb F_2^3\). The row determines \(f\). If \(f\) and each nonzero additive derivative of \(f\) are surjective, the two root sizes are \(4m+1\) and \(m+4\). For even \(m\), failure of surjectivity or a missing derivative value excludes at most
\[
 8\cdot7^m + 8m\cdot56^{m/2}
\]
of the \(8^m\) functions. At a fixed nonzero displacement, the \(m/2\) disjoint input pairs each have 56 allowed ordered output pairs when one derivative value is forbidden. This gives \(2N\ge8^m\) for every dyadic \(m\ge256\). [Recovering the function](dense-root-count/Green51GraphRowsIdentifiable.lean) · [Derivative count](dense-root-count/Green51MissingDerivativeCounts.lean) · [Transfer between coordinates](dense-root-count/Green51RootCardTransport.lean)

For \(m\ge16\), the first two direction-incidence counts give \(2^{4m}\le U\le8m\,2^{4m}\). Combining these bounds proves the conditional rate. [Direction incidences](dense-root-count/Green51DenseOneHoleDenominator.lean)

The notion of a primitive root follows Abboud, Fischer, Safier and Wallheimer. The finite root-size classification used here is in the preceding notebook result. [Recognizing Sumsets is NP-Complete, §3](https://arxiv.org/html/2410.18661v1#S3) · [Roots after one deletion](ONE-HOLE-ROOT-ORBITS.md)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ConditionalRootOrbitRate Green51DistinctRootOrbits` in the pinned Formal Conjectures Lake environment.
