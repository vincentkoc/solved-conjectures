# Full root spectra under reciprocal prime sampling

Choose \(r\ge1\) independently sampled primes \(p_i\le X\), with replacement, assigning \(p\) probability \(1/(p H_X)\), where \(H_X=\sum_{p\le X}1/p\). Write \(k=\prod_i p_i\). With probability tending to one, \(k\) is squarefree with exactly \(r\) prime factors, and one row \(B\subseteq\mathbb F_2^n\) of size \(k\) has all the following properties.

* \(B+B\) misses exactly one element and \(2^n\le2^{r+1}k\).
* Put \(D=\{(0,0)\}\cup(\{1\}\times B)\) and \(T=D+D\). For each \(ab=k\), some \(A\) with \(A+A=T\) has fibres of sizes \(a,b\).
* The set of root sizes is precisely \(\{a+k/a:a\mid k\}\), with \(2^{r-1}\) distinct values.

For \(X\ge2\), the probability that the product fails the sufficient condition \(\mathrm{Stratum}(r,k)\) is at most
\[
  \frac{r^2}{H_X}\bigl(H_{32\cdot2^{r+1}}+2(r+1)\bigr).
\]
This estimate concerns the specified prime sampling law. It permits repeats in the input and counts every repeated-prime tuple among the failures. [Probability bound and limit](reciprocal-prime-sampling/Green51ReciprocalPrimeTupleLaw.lean) · [Geometric conclusion](reciprocal-prime-sampling/Green51PrimeTupleRealizations.lean)

A sample succeeds if every coordinate exceeds \(32\cdot2^{r+1}\) and each larger prime exceeds the \((r+1)\)-st power of each smaller one. These spacings suffice for the previously constructed row. Legendre's factorial formula bounds \(\sum_{p\le Y}\log(p)/p\) by \(2\log Y\), so the unnormalized reciprocal mass of \([p,p^e]\) is at most \(2e\). Independence and a union bound over coordinate pairs give the displayed estimate. The signed notebook's elementary lower bound on \(H_X\) gives the limit. [Factor spacing](COMPLETE-DIVISOR-SPECTRA.md) · [Prime window estimate](reciprocal-prime-sampling/Green51LogWeightedPrimes.lean) · [Failure events](reciprocal-prime-sampling/Green51IndependentWindowBounds.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ReciprocalPrimeTupleLaw` in the pinned Formal Conjectures Lake environment.
