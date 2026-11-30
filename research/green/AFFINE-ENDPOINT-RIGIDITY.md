# Arithmetic progressions and the endpoint bound for affine triples

Let \(A\) be a finite set of \(n\ge4\) integers, and let \(n_0,n_1,n_2\) be its residue counts modulo three. Count the ordered pairs \((x,y)\in A^2\) with \(x\ne y\) and \(z=x+3(y-x)\in A\), exactly as in Green 24. Write \(M(A)\) for this count. Since \(x\equiv z\pmod3\), we have \(M(A)\le\sum_i n_i(n_i-1)\). **Equality holds exactly for arithmetic progressions with common difference prime to three.** [Pinned count and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/24.lean) · [Equality theorem](Green24EndpointEquality.lean)

Consequently, if the three counts are balanced (each equals \(q\) or \(q+1\) for \(n=3q+t\), \(0\le t<3\)), the exact maximum is \(3q(q-1)+2qt\). The interval attains this maximum for every \(n\ge4\). The unrestricted maximum remains open. Aaronson discusses the one-third conjecture for both signs of the dilation. The interval lower bound has also been formalized in OMA, and Theorem 1.4 of *Affine Copies of Three-Point Patterns in Sets of Integers* gives the unrestricted upper coefficient \(47/122\). [Balanced maximum](Green24BalancedIntervalMaximum.lean) · [Aaronson](https://doi.org/10.1112/blms.12253) · [OMA interval bound](https://github.com/lefttosolve2/open-math-agents/pull/32280) · [Unrestricted upper bound](https://arxiv.org/abs/2609.02308)

## Sharp stability estimate

Call a window of four consecutive elements of the sorted set irregular if its three gaps differ somewhere. Let \(B(A)\) count these windows and put \(D(A)=\sum_i n_i(n_i-1)-M(A)\). Then
\[
 B(A)\le 2D(A).
\]
The set \(\{0,1,2,4,6\}\) has two irregular windows and one missing ordered pair, so the factor two is sharp. [Stability proof](Green24EndpointWindowStability.lean) · [Sharp example](Green24EndpointSharpWindow.lean)

To prove the estimate, choose two of the window’s four entries in the same residue class. A pair realizing both orientations forces its two trisection points to be entries of the window. Four ordered entries then leave room only for the entire window to be an arithmetic progression. When a trisection is missing, choose an orientation whose first endpoint is in the first two positions for an increasing pair, or in the last two for a decreasing pair. A pair in a single adjacent gap misses both orientations, which makes this choice possible. The rank of an ordered pair’s first endpoint now leaves at most two possible window starts. [Four-point lemma](Green24TrisectionWindow.lean) · [Ordered endpoints](Green24AffineEndpointCount.lean)

The exact count also gives an unrestricted finite penalty:
\[
  3M(A)+\tfrac32 B(A)+3n
  \le n^2+(n_0-n_1)^2+(n_1-n_2)^2+(n_2-n_0)^2.
\]
If every pair of residue counts differs by at most \(en\), then \(M(A)\le(1/3+e^2)n^2-n\). In particular, residue-balanced or asymptotically equidistributed families cannot exceed the conjectured leading coefficient. [Residue-bias bounds](Green24EndpointBias.lean)

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed all ten modules. All 51 named declaration reports agreed with development. Each used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the definition of `Green24.max013AffineTranslates`, the type of `Green24.variants.conjecture`, both dilation signs, the saturation criterion, the finite stability inequality and the balanced maximum. The source inventory covered 282 pinned upstream sources and 1,410 object components. An exhaustive check of 131,072 sets containing zero in `[0,17]` confirmed the classification and two-window bound.
