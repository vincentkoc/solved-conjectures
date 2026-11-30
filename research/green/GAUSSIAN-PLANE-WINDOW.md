# Gaussian transition for affine hyperplanes

Choose each point of \(\mathbb F_2^d\) independently with probability \(p_d\) and let \(A\) be the resulting set. Write \(N=2^d\) and \(\lambda_d=(N-1)(1-p_d^2)^{N/2}\) for the expected number of nonzero vectors outside \(A+A\). For every real \(x\),
\[
 \frac{\lambda_d-d}{\sqrt d}\longrightarrow x
 \quad\Longrightarrow\quad
 \Pr(A+A\text{ contains an affine hyperplane})\longrightarrow\Phi(-x),
\]
where \(\Phi\) is the standard normal distribution function. Every \(x\) occurs with \(\lambda_d=d+x\sqrt d\) for all sufficiently large \(d\). At \(\lambda_d=d\) the limiting probability is \(1/2\). The finite probability uses the largest affine coset dimension from Green 51. [Gaussian transition and calibration](gaussian-plane-window/Green51GaussianPlaneWindow.lean) · [Dimension event](omission-hyperplane-window/Green51LargestPlaneEvent.lean)

The same transition can be read from the sampling probability. If
\[
 \sqrt d\left(\frac{Np_d^2}{2}-\log\frac{N-1}{d}\right)\longrightarrow y,
\]
then the limiting probability of a hyperplane is \(\Phi(y)\). A larger sampling probability produces fewer missing directions, which accounts for the opposite sign in the two formulas. The error from replacing \(\log(1-p_d^2)\) by \(-p_d^2\) vanishes after multiplication by \(N\sqrt d\) in this window. [Sampling scale](gaussian-plane-window/Green51SamplingWindowTransfer.lean)

For independent marks at the individual vacancy probability, the count is binomial with mean \(\lambda_d\). Its centered characteristic function converges to that of the standard Gaussian after scaling by \(\sqrt{\lambda_d}\). Mathlib's continuity theorem for characteristic functions gives weak convergence, and the Gaussian puts zero mass at a cutoff point. The finite hyperplane bounds compare the physical probability with binomial probabilities below \(d\) and below \(d+t\), with an additional upper error \(4/2^t\). Both cutoffs have the same limit for each fixed \(t\). Letting \(t\) grow then removes the upper error. [Binomial limit](gaussian-plane-window/Green51TriangularBinomialCLT.lean) · [Physical comparison](gaussian-plane-window/Green51PhysicalGaussianPlaneWindow.lean) · [Finite hyperplane bounds](OMISSION-HYPERPLANE-WINDOW.md)

Alon and Zamir study the family of distinct binary sumsets and its relation to sets containing a linear hyperplane. The sampling here assigns each root \(A\) its Bernoulli probability. Green 51's extremal question remains open. [Alon and Zamir, *Sumsets in the Hypercube*](https://doi.org/10.1137/24M165569X) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Direct enumeration checked hyperplane recognition on all 65,808 root samples and all 32,904 punctured direction sets in dimensions two through four. Numerical comparisons checked 1,350 binomial transforms, 1,001 logarithmic remainder bounds and 30 parameter calibrations. The convergence statements are proved in Lean.


Independent qualification checked 363 notebook source hashes and 366 kernel objects. There were 347 prior dependency-closed receipts and 19 fresh checks, including both pinned host modules and the literal comparison. The 16 new modules matched independently compiled objects byte for byte. All 39 new declarations and 1262 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51GaussianPlaneWindow
~~~
