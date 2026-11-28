# Sparse reduced classes forced by a small prime theta sum

Write \(X=2^k\) and \(L_X=4\,\operatorname{lcm}(1,\ldots,2X)\). There is an explicit set \(\mathcal E_k\subseteq(\mathbb Z/L_X\mathbb Z)^\times\) such that, for every fixed integer \(A\ge0\),
\[
   \frac{|\mathcal E_k|}{\varphi(L_X)}\le X^{-A}
   \qquad\text{for all sufficiently large }k.
\]
For every prescribed minimum \(k_0\), every sufficiently large odd prime with \(S(p)\le p\log p/100\) belongs to one of these classes at some \(k\ge k_0\), with \(2X<p\). At the same shell an actual horizontal witness has length \(X\le N\le 2X\), with \(\exp(\sqrt{\log p}/512)\le N\le p^{7/8}\). The prime statement uses the integer \(S\) imported from the pinned source. It includes any sufficiently large counterexample to positivity, in particular one with \(p\equiv1\bmod8\). [All-orders prime obstruction](ThetaHorizontalArbitraryDecay.lean) · [Transfer to the original prime](ThetaHorizontalPrimeObstruction.lean) · [Pinned definition and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://arxiv.org/abs/2501.03234)

## Kernel replay

Independent Lean 4.33.1 replay checked 91 modules, including the 90 notebook sources and the pinned DeepMind source. All 364 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The finite set

Put \(M=2^{50}(k+1)^2\), \(D=\lfloor X/(8M)\rfloor\), \(T=X/(2M)\). A unit \(u\) belongs to \(\mathcal E_k\) if its representative has some horizontal prefix of length \(D\le N\le2X\) and some integer multiplier \(0<|j|\le MX\) for which the absolute sum exceeds \(T+2D\). The phase at denominator \(d\) is \(e(-j u^{-1}/(4d))\), with the inverse taken modulo \(4d\) and \(e(t)=\exp(2\pi i t)\). Each signal in the original dyadic shell passes this test. Negative multipliers have the same norm as their positive opposites. [Finite definition](ThetaHorizontalGridExceptions.lean) · [Containment](ThetaHorizontalShellSignal.lean) · [Common period](ThetaHorizontalCommonPeriod.lean)

For integers \(M>0\), \(8M\le X\), the finite bound for this construction is
\[
 \frac{|\mathcal E|}{\varphi(L_X)}
 \le \frac{69696}{X}\,\frac{L_X}{\varphi(L_X)}
       \max_{t\le(2X)^4}\tau(t)\,M^8.
\]
Here the divisor count at zero is defined as zero. To see the saving in \(X\), round a prefix down to a multiple of \(D\) and omit its first \(D\) terms. The change in norm is at most \(2D\). The grid has \(O(M)\) endpoints and \(MX\) multipliers. For a fixed endpoint and positive multiplier, orthogonality computes the complete fourth moment as the period times the number of equal frequency-pair sums modulo the period. Above the lower cutoff \(D\), each cyclic frequency has at most \(1+\lfloor 2j/D\rfloor\) integer lifts. At a fixed lift the pair solves a rational two-reciprocal equation. [Explicit estimate](ThetaHorizontalThinClasses.lean) · [Mesh error](ThetaHorizontalPrefixGrid.lean) · [Fourth moment](ThetaHorizontalFourthMoment.lean) · [Block estimate](ThetaHorizontalBlockMoment.lean)

If the common reciprocal sum is \(a/b>0\), the equation \(axy=b(x+y)\) gives \((ax-b)(ay-b)=b^2\); one factor determines the ordered pair. Taking \(b\) from a representative pair bounds its divisor count by the maximum above. This counting argument is classical, as is the equal-sums energy problem for more reciprocals; Bourgain and Garaev give the factorization in Lemma 8 and record Karatsuba's higher-order rational energy bound in Lemma 4. Here the frequencies are the integers \(jL_X/(4d)\) in a common period, and the consequence concerns simultaneous exceptions across the prefix and multiplier in the theta witness. A dyadic Chebyshev estimate gives \(L_X/\varphi(L_X)\le e^5(k+1)^4\). The divisor bound absorbs the remaining loss at every fixed positive exponent. [Rational fibres](ThetaReciprocalPairFibres.lean) · [Cyclic collisions](ThetaHorizontalCollisions.lean) · [Unit normalization](ThetaHorizontalUnitCost.lean) · [Bourgain–Garaev, §§7–8](https://arxiv.org/html/1211.4184)

## Why every fixed power is available

For a signed relation between the reciprocals of \(2r\) positive denominators, clearing their product shows that each denominator divides the product of the others. Thus every product of two of the denominators, including a repeated index, divides the full product. Taking least common multiples twice gives \(Q^2\mid\prod_i d_i\), where \(Q=\operatorname{lcm}_i d_i\). For \(d_i\le R\), this puts \(Q\le R^r\). Once \(Q\) is fixed each coordinate has at most \(\tau(Q)\) possibilities. The result is \(R^{r+o(1)}\) exact equal-sum pairs at each fixed order. Karatsuba's classical estimate gives an explicit logarithmic loss. The notebook proves the qualitative exponent directly. [Least common multiple argument](ThetaReciprocalTupleLcm.lean) · [Rational tuple count](ThetaReciprocalTupleEnergy.lean) · [Karatsuba's estimate as quoted in Lemma 4](https://arxiv.org/html/1211.4184#S7)

For the cyclic energy, split each residue into its integer lifts. Cauchy–Schwarz charges at most \(1+\lfloor rj/D\rfloor\) per residue. Orthogonality now bounds the \(2r\)-th moment of the original wave. Taking the union over the grid and the multipliers gives, for a constant \(C_r\) depending only on \(r\),
\[
 \frac{|\mathcal E|}{\varphi(L_X)} X^r \le
 C_r\,\frac{L_X}{\varphi(L_X)}
 \left(\max_{t\le ((2X)^r)^4}\tau(t)\right)^{2r} M^{2r+4}X .
\]
The divisor and logarithmic factors cost \(X^{o(1)}\) for each fixed \(r\). The formal proof takes \(r=A+3\) and absorbs both losses explicitly. [Cyclic lifts](ThetaHorizontalLiftEnergy.lean) · [Even Fourier moments](ThetaHorizontalHighMoments.lean) · [Maximal estimate](ThetaHorizontalMaximalMoments.lean) · [Finite cost](ThetaHorizontalMomentCost.lean)

## Haar consequence and pointwise frontier

The shell fractions are summable. For the normalized Haar probability on the profinite units, projection modulo \(L_X\) assigns \(\mathcal E_k\) mass exactly \(|\mathcal E_k|/\varphi(L_X)\). The first Borel–Cantelli lemma therefore shows that almost every compatible unit enters only finitely many exceptional shells. All bounds here are unconditional. The prime itself chooses the shell, and the period grows with it. A pointwise exclusion or direct control of primes entering these moving sets remains open. [Haar theorem](ThetaHorizontalHaarObstruction.lean) · [Earlier horizontal witness](ThetaHorizontalWitness.lean) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Left to Solve](https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_4_2.R1.H1)

Replay the two roots from the pinned Lake environment with the notebook runner and module names `ThetaHorizontalArbitraryDecay ThetaHorizontalHaarObstruction`.

Codex assisted with the derivation and Lean formalization.
