# Repeated mixed sums in even cyclic groups

At every sufficiently large even order \(q\), every ordinary two-basis \(D\) in \(\mathbb Z/q\) satisfies
\[
 |D|^2\ge 2q+4.
\]
If four divides \(q\), the lower bound improves to \(2q+8\). [Divisibility-by-four theorem](Green33DyadicMixedSurplus.lean)

There is also a structural conclusion. Write \(q=2N\), with \(a\) even labels and \(b\) odd labels in \(D\), and put \(k=a+b\). If \(k\) is sufficiently large, \(k^2\le 2q+H\), and \(4H+1\le k\), then \(ab>N\). Some odd residue therefore has two different mixed-parity representations, even when the two orders of each pair are identified. When \(N\) is even, \(ab\) is even and at least \(N+2\). The size threshold is absolute and \(H\) may vary. The estimates concern an additive deficit at even orders. Green 33 asks whether some unbounded sequence of cyclic orders admits relative error tending to zero. [Even-order theorems](Green33EvenOrderMixedSurplus.lean) · [Pinned Green 33 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

## The finite inequality

Suppose \(A,B\subseteq\mathbb Z/N\) have sizes \(a,b\), give unique representations of every residue as \(A+B\), and are each centrally symmetric. Assume \((A-A)\cup(B-B)=\mathbb Z/N\). Put \(r=\omega(N)\) and \(W=(a-b)^2+a+b\). Then \(N=ab\) and for \(N>1\),
\[
 2\varphi(N)\min(a,b)^2\ \le\ 2^r N W.
\]
The dependence on \(N\) yields inequalities at every fixed positive integral exponent \(j\):
\[
 (a+b)^{2j}\ \le\ 6^j(4^j)^{4^j}\,N W^j.
\]
In particular, for each fixed \(T\), all sufficiently large such tilings satisfy \((a-b)^2>T(a+b)\). [Finite inequality](Green33TilingParityImbalance.lean) · [Power bounds](Green33TilingPowerGap.lean) · [Elementary prime-divisor estimates](Green33PrimeFactorSieveCost.lean)

To prove the finite bound, let \(J\) be any quotient kernel and let \(P_A(J)\) count ordered pairs in \(A^2\) whose difference lies in \(J\). Cauchy–Schwarz on the residue classes gives \(P_A(J)\ge a^2|J|/N\). Reflection exchanges the two entries of a representation after applying the central symmetry. At most \(a\) pairs in \(A^2\) are fixed, and at most \(b\) in \(B^2\). Applying this count outside \(J\) gives
\[
 P_A(J)+P_B(J)\le 2|J|+W.
\]
The lower estimate for \(B\) then yields \(0\le N P_A(J)-a^2|J|\le NW\). [Quotient variance](Green33ReflectedQuotientVariance.lean)

Sands' divisor exclusion for direct cyclic tilings implies that one of \(A,B\) has no unit difference. Take this to be \(A\). Sieve the signed difference counts \(N P_A-a^2\) over the zero classes of the prime divisors of \(N\). Their total on the units is \(-a^2\varphi(N)\). On every intersection of prime classes, the sum lies between 0 and \(NW\). Center twice each such sum by subtracting \(NW\). The signed constant terms cancel because \(N>1\), and each centered sum has absolute value at most \(NW\). Inclusion–exclusion gives the claimed factor \(2^{r-1}\) in the bound on \(a^2\varphi(N)\). [One-sided sieve](Green33OneSidedUnitSieve.lean) · [Sands' exclusion, Łaba and Londner, Theorem 2.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/combinatorial-and-harmonicanalytic-methods-for-integer-tilings/21F92E36210451C3039EA5CC6D1883E8)

## Ordinary bases

Projection onto the odd residues forces \(ab\ge N\). At equality the odd residues form a direct tiling by the parity layers. The uniform reflection theorem supplies a center when \(k^2\le4N+H\), \(4H+1\le k\), and \(k\) is large. Reflection preserves both layers and converts the remaining coverage into the difference-cover hypothesis of the finite bound. The exact identity
\[
 k^2-4N=(a-b)^2+4(ab-N)
\]
would give \((a-b)^2\le H\) if \(ab=N\), contradicting the bound with \(T=1\). Thus \(ab\ge N+1\). A deficit below four would itself force \(ab=N\), giving the uniform four-unit gap. When \(N\) is even, a reflection that preserves both layers gives consecutive centers \(s,s-1\). For a reflected set \(A\) the sum identity \(a s=2\sum_{x\in A}x\), reduced modulo two, forces its center to be even if \(a\) is odd. Consecutive centers cannot both be even, so \(ab\) is even. A reflection interchanging the layers forces \(a=b\) and at least \(a\) mixed pairs over a single residue. The excess then exceeds the assumed deficit budget at large size. Thus the positive mixed surplus is at least two at every large modulus divisible by four. At order sixteen the layers \(A=\{0,4\}\), \(B=\{0,1,6,7\}\) in \(\mathbb Z/8\) give an ordinary basis with unique mixed sums and deficit four. [Reflection theorem](Green33AbelianBoundedDefect.lean) · [Layer coordinates and unit sieve](EVEN-SQUARE-RIGIDITY.md) · [Order-sixteen example](Green33EvenOrderMixedSurplus.lean)

## Verification

Enumeration checked 1,087,056 quotient inequalities for 174,004 ordered reflected pairs satisfying difference coverage, with \(ab=N\le24\), \(a,b\le10\), and zero in each set. Of these, 1,108 pairs also tiled directly and passed the unit inequality. The canonical comparison uses the original cyclic group, ordinary sumset and the normalization by twice the group order. The independent Lean 4.33.1 replay starts at **Green33DyadicMixedSurplus**, covering 89 notebook modules and 13 axiom reports in the seven new files. Codex assisted with the formalization. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)
