# When a Bernoulli binary sumset contains an affine hyperplane

Choose each point of \(\mathbb F_2^d\) independently with probability \(p\), and write \(A\) for the resulting set. Put \(N=2^d\), \(q=(1-p^2)^{N/2}\), and \(\lambda=(N-1)q\). Thus \(\lambda\) is the expected number of nonzero directions outside \(A+A\). For any fixed \(\varepsilon>0\), the probability that \(A+A\) contains an affine hyperplane tends to one if \(\lambda\le(1-\varepsilon)d\) eventually. It tends to zero if \(\lambda\ge(1+\varepsilon)d\) eventually. Both statements allow arbitrary choices of \(p=p_d\). The event is exactly that the largest coset dimension of \(A+A\), defined as in Green 51, is at least \(d-1\). [Dimension criterion](omission-hyperplane-window/Green51LargestPlaneEvent.lean) · [Threshold](omission-hyperplane-window/Green51OmissionHyperplaneWindow.lean)

A gap much larger than \(\sqrt d\) suffices on either side. More precisely, for \(0<g\le d/4\) with \(d/g^2\to0\), the lower conclusion holds when \(\lambda+g\le d\) and the upper conclusion when \(\lambda\ge d+2g\). Compare the input to the unique sampling probabilities with these reference means. Increasing the sample under the usual monotone coupling increases the chance that its sumset contains a hyperplane. This comparison extends the bounds to means arbitrarily far from \(d\), including the two deterministic endpoints. [Sampling order](omission-hyperplane-window/Green51PlaneSamplingOrder.lean) · [Global bounds](omission-hyperplane-window/Green51GlobalPlaneEnvelopes.lean) · [Limits](omission-hyperplane-window/Green51PlaneThresholdLimits.lean)

For finite \(d\ge2\), let \(K\sim\mathrm{Bin}(N-1,q)\), let \(P\) denote the hyperplane probability, and put \(\delta=64\lambda^2d^{3/2}/\sqrt N\). If \(\lambda\ge1\) and \(4\lambda^4d^3/N\le1/1024\), then for every integer \(t\ge0\),
\[
 \Pr(K<d)-\delta\ \le P\le\ \Pr(K<d+t)+4\,2^{-t}+\delta .
\]
Fewer than \(d\) missing directions fit in a proper linear subspace. For the upper bound, a hyperplane in the sumset forces all missing directions into the opposite affine hyperplane. In the independent model, for each such hyperplane \(H\) the expectation of \(2^{|D|}\mathbf1_{\{D\subseteq H\}}\) is at most two. Summing over the possible \(H\) and applying the earlier labelled omission estimate gives the finite inequality. [Independent hyperplane count](omission-hyperplane-window/Green51VacantPlaneFamily.lean) · [Binomial comparison](omission-hyperplane-window/Green51OmissionHyperplaneWindow.lean) · [Labelled omission estimate](GROWING-OMISSION-LAW.md)

Alon and Zamir used affine hyperplanes in their enumeration of distinct binary sumsets. Christofides and Markström studied diameter thresholds for random Cayley graphs. Here the sampling measure is on \(A\), so a sumset has the weight of all its sampled roots. Green 51 asks for an extremal guarantee. [Alon and Zamir](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf) · [Christofides and Markström](https://arxiv.org/abs/1108.3547) · [Earlier hyperplane estimates](HYPERPLANE-THRESHOLD.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

An independent enumeration checked all 32,904 subsets of nonzero directions in dimensions two through four. The span recursion also checked 34 weighted laws and 376 finite count inequalities in dimensions two through eight.

Independent qualification checked 347 notebook source hashes and 350 kernel objects. There were 329 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 53 new declarations and 1223 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51OmissionHyperplaneWindow
~~~
