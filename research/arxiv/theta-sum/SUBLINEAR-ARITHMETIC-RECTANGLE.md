# A sublinear arithmetic approximation to the prime theta sum

For every \(\varepsilon>0\), choose \(a>3/4\) and \(b>0\) with \(a+b<1\) and \(a+b\le3/4+\varepsilon\). Let \(J\) and \(K\) count the positive odd integers up to \(p^a\) and \(p^b\), respectively. For \(u=2j+1,\ v=2k+1\) define
\[
 \sigma_p(u,v)=
 \begin{cases}
 0&u\mid v,\\
 +1&\text{the least residue of }v p^{-1}\bmod u\text{ is odd},\\
 -1&\text{otherwise}.
 \end{cases}
\]
Along all primes \(p\to\infty\), the signed sum in the paper satisfies
\[
 \frac{S(p)}p=\frac12\log p+C_{\rm diag}+
 \frac8{\pi^2 p}\sum_{j<J,\ k<K}\sigma_p(2j+1,2k+1)
 \left\lfloor\frac{p}{(2j+1)(2k+1)}\right\rfloor+o(1).
\]
Here \(C_{\rm diag}\) is the explicit real constant in the earlier diagonal limit. The same formula holds when the floor divided by \(p\) is replaced by \(1/[(2j+1)(2k+1)]\). The error is pointwise along the primes. No prime-density exception is needed. [Prime transfer](ThetaSublinearRectangle.lean) · [Diagonal constant](ThetaDiagonalConstant.lean) · [Pinned integer sum and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234)

There are \(JK\le p^{3/4+\varepsilon}\) arithmetic cells. The signed integer accumulator and all its partial sums have magnitude at most \(pJK\) by summing absolute values of the individual terms. Each row uses a single inverse of \(p\bmod u\), and each cell uses integer multiplication, division, and a parity test. This count measures the evaluation of the arithmetic term. The theorem gives an additive \(o(p)\) approximation to \(S(p)\). The proof also works for \(a>1/2\) if supplied with the classical complete Kloosterman bound \(2\sqrt p\) in the stated normalization. [Integer rounding](ThetaIntegerRectangle.lean) · [Finite error](ThetaRectanglePrimeBound.lean) · [Cutoff sizes](ThetaRectangleScales.lean) · [Weil, On Some Exponential Sums](https://doi.org/10.1073/pnas.34.5.204)

## Kernel replay

Independent Lean 4.33.1 replay checked 55 modules, including the 54 notebook sources and the pinned DeepMind source. All 284 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Cancellation over composite denominators

For odd \(u<p\), the parity function on \(\mathbf Z/u\mathbf Z\), extended by zero at zero, is odd. Its additive Fourier coefficient at \(t=0\) vanishes. The two geometric progressions in its Fourier transform give coefficient magnitude bounded by \(2u/|h|\), where \(h\) is the signed least residue of \(2t\). Summing the character over any consecutive interval of numerator indices gives the bound \(u/|r|\), where \(r\) represents \(2t p^{-1}\bmod u\). Fourier inversion therefore bounds the absolute signed sum in that interval by \(2u\sum_{t\ne0}|hr|^{-1}\). This holds also at composite odd moduli. [Fourier identity and interval bound](ThetaReciprocalRowTransform.lean)

Each frequency determines a different signed pair \((h,r)\) at a fixed denominator. A denominator contributing to that pair divides \(pr-h\), which is nonzero because \(0<|r|\) and \(|h|\le p/2\). Its absolute value is at most \(p^4\). Write \(D(p)=\max_{1\le n\le p^4}\tau(n)\) and \(H=H_{\lfloor p/2\rfloor}\). Interchanging the order of summation bounds the sum over all denominators of these weighted frequency costs by \(D(p)(2H)^2\). For every fixed \(s>0\), \(D(p)=O_s(p^s)\). Abel summation against the decreasing cotangent weight now bounds the contribution of *all* numerators \(k\ge K\) to the normalized strip by \(4D(p)(2H)^2/(2K+1)\), uniformly in its denominator cutoff. [Signed divisor incidence](ThetaRowDivisorIncidence.lean) · [Frequency injection](ThetaReciprocalRowDivisors.lean) · [Cotangent tail](ThetaCotangentRectangle.lean)

The denominator tail uses the previously checked elementary three-quarter-power completion. Linearizing the retained cotangent products costs at most \(2JK/p\) after normalization. Rounding the rational sum itself to denominator \(p\) costs at most \(JK/p\). At the balanced cutoffs \(a=5/6,\ b=1/12\), the rational approximation to \((S(p)-D_{\rm diag}(p))/p\) has error at most \(30p^{-1/12+\eta}\) for every fixed \(\eta>0\) and all sufficiently large odd primes. Here \(D_{\rm diag}\) is the exact divisible diagonal. Both linearization and rounding errors go to zero when \(a+b<1\). [Denominator completion](ThetaNondivisibleCone.lean) · [Elementary complete kernel](ThetaReciprocalCutoff.lean) · [Linearization by cells](ThetaArithmeticRectangle.lean)

## What remains for sign

The pinned Conjecture 4.4, for every fixed natural slope, is equivalent to the displayed finite model tending to \(+\infty\) on the primes. In particular an infinite sequence of counterexamples to positivity would require the arithmetic term, with its factor \(8/\pi^2\), to be at most \(-\frac12\log p-C_{\rm diag}+o(1)\) there. The rectangle estimates its omitted terms. Establishing a uniform lower bound for the retained signed integer sum is the remaining obstacle. [Exact growth equivalence](ThetaSublinearRectangle.lean) · [Existing Hardy-sum reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

Codex assisted with the derivation and Lean formalization.
