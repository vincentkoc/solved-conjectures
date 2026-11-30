# Detecting a hidden affine flat in a random binary sumset

Choose each point of \(\mathbb F_2^d\) independently with probability \(p_d\) to form \(A\). Fix a codimension \(r\ge1\). Given \(A\), choose uniformly from the \(Z_r(A)\) affine flats of codimension \(r\) contained in \(A+A\), whenever this number is positive. Draw \(h\) independent uniform points from that one flat. Let \(V_{r,h}(A)\) be the total variation distance from \(h\) independent uniform ambient points. The observer knows \(A\). [Sampling likelihood](sumset-hidden-quotient-flats/Green51QuenchedFlatSampling.lean) · [Carriers in the original sumset](sumset-hidden-quotient-flats/Green51ActualQuotientSampling.lean)

Write \(s_r=r\log 2/[-\log(1-2^{-r})]\) and \(\lambda_d=(2^d-1)(1-p_d^2)^{2^{d-1}}\), the expected number of missing nonzero sums. Suppose
\[
 \frac{\lambda_d-s_rd}{\sqrt{s_rd}}\longrightarrow x,\qquad
 \frac{h_d}{\sqrt{d/s_r}}\longrightarrow t .
\]
Then every fixed \(0<\delta<1\) gives
\[
 \Pr\{V_{r,h_d}(A)>\delta\mid Z_r(A)>0\}
    \longrightarrow 1-\frac{\Phi(-x-t)}{\Phi(-x)} .
\]
Here \(\Phi\) is the standard normal distribution function. The mass at zero and one accounts for the entire limiting conditional law. For \(h_d=o(\sqrt d)\), the conditional distance converges to zero in probability. At the midpoint \(x=0\), choosing \(h_d\sim\sqrt{d/s_r}\) gives limiting mass \(1-2\Phi(-1)\) at one for every fixed codimension. [Common sampling scale and the codimension-two case](sumset-hidden-quotient-flats/Green51HiddenQuotientExperiments.lean)

To see the role of \(h\), draw \(k\) independent ambient points that a candidate flat must avoid, and \(h\) that it must contain. Set \(n=d-r\) and suppose \(h\le n\). Among graphs of linear maps from \(\mathbb F_2^n\) to \(\mathbb F_2^r\), the mean number of candidates is \(S=2^{r(n-h)}(1-2^{-r})^k\). Two graphs whose difference has rank \(j\) receive an extra relative weight \(2^{(r-j)h}\) from the positive samples. The resulting second moment has the same rank bound as in dimension \(n-h\). For \(S\ge1\), averaging over affine coordinate changes gives relative variance at most \(r\,2^{r^2}S^{-1/r}\) for the complete family of distinct affine flats. [Mixed graph moments](sumset-hidden-quotient-flats/Green51MixedGraphMoments.lean) · [Variance of the complete family](sumset-hidden-quotient-flats/Green51TotalMixedIncidences.lean)

For a fixed tuple of omitted points, normalizing the number of surviving flats through each query tuple gives the actual hidden-flat likelihood. A small mean-square error before normalization controls the total variation distance after normalization. In the opposite regime, \(Z\) survivors can support at most \(Z2^{-rh}\) of the ambient query tuples. These two estimates sandwich a bounded event between vacancy-count cutoffs. The labelled omission comparison for the actual sumset then transfers the Gaussian count law. [Early bound](sumset-hidden-quotient-flats/Green51MixedRowTail.lean) · [Late bound](sumset-hidden-quotient-flats/Green51SamplingCarrierSupport.lean) · [Physical limit](sumset-hidden-quotient-flats/Green51SamplingWindowLimit.lean)

Exact rational enumeration checked 120 finite slice bounds in ambient dimensions two through four, including 4,186 normalized hidden laws. Chen and Greenhill studied thresholds for patterns in independent random point sets. Kim, Lund, Pham and Yoo studied point-flat incidence and blocking thresholds. The sampling experiment here selects its carrier inside the observed sumset. The pinned Green 51 and Green 53 extremal questions remain open. [Chen and Greenhill](https://arxiv.org/abs/1805.03778) · [Kim, Lund, Pham and Yoo](https://arxiv.org/abs/2203.12801)

Independent qualification checked 443 notebook source hashes and 446 kernel objects. There were 425 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 58 new declarations and 1492 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51HiddenQuotientExperiments
~~~
