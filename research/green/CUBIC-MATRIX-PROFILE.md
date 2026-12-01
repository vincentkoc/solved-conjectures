# Cubic graph covers at every fixed offset

Let \(K=\mathbb F_{2^m}\). Take \(n=2m+c\) graphs with any prescribed constants \(z_i\), and sample each pair \((u_i,b_i)\) independently and uniformly in \(K^\times\times K\). Write \(P\) for the probability that the sumsets \(\Gamma_i+\Gamma_i\), taken together, contain every point with nonzero first coordinate, where \(\Gamma_i\) is the graph of \(u_i x^3+b_i x^{2^e}+z_i\).

For each fixed integer \(c\), the following limits hold uniformly in \(K\), the constants, and every exponent for which \(s\mapsto s^{2^{e+m}-3}\) maps \(K^\times\) onto itself. The choice \(e=2\) always qualifies. [Cover probability limits](cubic-matrix-profile/Green51CubicCriticalMatrixProfile.lean)

| Parity of \(m\) | Limit as \(m\) grows in that parity |
| --- | --- |
| Even | \(\displaystyle\sum_{k=1}^{\infty}(-1)^{k-1}2^{kc-k(k+1)/2}\) |
| Odd, \(c<0\) | \(0\) |
| Odd, \(c\ge0\) | \(\displaystyle\prod_{k=1}^{\infty}(1-2^{-c-k})\) |

With \(2m-1\) graphs, the even-dimensional limit lies strictly between \(0.220642\) and \(0.220644\). With \(2m\) graphs it is approximately \(0.38967848\), while the odd-dimensional limit is approximately \(0.28878810\). [Series and truncation bound](cubic-matrix-profile/Green51BinaryCriticalSeries.lean) · [Certified interval](cubic-matrix-profile/Green51CubicMatrixErrorEnvelope.lean)

Fix the leading coefficients \(u_i\). The trace equations give a subspace of \(\mathbb F_2^n\) to quotient out. After projection the random coefficients \(b_i\) induce a uniform linear map. A zero projected target requires injectivity. A nonzero target requires its absence from the image. The probability of exceptional leading coefficients is at most \(2(2^m-1)(3/5)^n\) when \(2^m\ge6\). For odd \(m\) and \(n<2m\), the separate kernel bound is \(2^{-(n-m)}\) when \(n\ge m\). [Conditional law](cubic-matrix-profile/Green51CubicFixedMatrixLaw.lean) · [Finite bounds for the graph sample](cubic-matrix-profile/Green51CubicRectangularWindows.lean)

For a specified nonzero target, let \(E(d,t)\) be the probability it is missed by \(d\) independent uniform columns in dimension \(t\ge1\). Conditioning on the first column gives a recurrence. It implies \(2^dE(d,t+1)+(2^t-1)E(d,t)=2^t\). Along \(t-d=c\) this gives the series above with a geometric error estimate for the finite matrix probability. Direct enumeration of 74,958 binary matrices checked 20 rank distributions and target-miss frequencies. An independent rank-count formula checked 85 further rectangular cases across 17 signed offsets. [Column recurrence](cubic-matrix-profile/Green51BinaryColumnRecurrence.lean) · [Limit identity](cubic-matrix-profile/Green51BinaryCriticalMassRecurrence.lean)

Fulman and Goldstein studied the limiting rank distribution of rectangular matrices over finite fields. Fouque and Leurent computed the probability that a uniform binary target is in the image by averaging over rank. Here those matrix laws enter through the exact projected trace equations for the graph sample. The earlier notebook gives finite parity bounds at two row counts. The unrestricted Green 51 problem remains open. [Fulman and Goldstein](https://doi.org/10.1214/13-AOP889) · [Fouque and Leurent, appendix A](https://who.paris.inria.fr/Gaetan.Leurent/files/IFSB_RSA08.pdf#page=14) · [Earlier parity bounds](CRITICAL-CUBIC-PARITY.md)

Independent qualification checked 626 notebook source hashes and 629 kernel objects. There were 287 prior dependency-closed receipts and 342 fresh checks, including both pinned host modules and the literal comparison. The 21 new modules matched independently compiled objects byte for byte. All 65 new declarations and 2094 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CubicCriticalMatrixProfile
~~~
