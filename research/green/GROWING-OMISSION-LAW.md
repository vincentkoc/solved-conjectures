# Missing directions in a Bernoulli binary sumset

Choose each point of \(\mathbb F_2^d\) independently with probability \(p\), where \(d\ge2\), and call the resulting set \(A\). Write \(N=2^d\). Let \(D\) be the set of nonzero vectors outside \(A+A\). Each vector is missing with probability \(q=(1-p^2)^{N/2}\), so the expected number of misses is \(\lambda=(N-1)q\).

Let \(D_0\) mark each nonzero vector independently with the same probability \(q\). If \(\lambda\ge1\) and \(\lambda^4d^3/N\to0\), then the total variation distance between \(D\) and \(D_0\) tends to zero. The bound holds simultaneously for all events on the labelled set of directions and for every test with values in \([0,1]\). In particular, the number of missing directions can grow as any fixed power of \(d\). Every prescribed mean in \([0,N-1]\) is realized by a choice of \(p\). [Event law](growing-omission-law/Green51GrowingOmissionLaw.lean) · [Calibration](growing-omission-law/Green51VacancyCalibration.lean)

Two distinct directions are both missing with probability \(r=(1-4p^2+4p^3-p^4)^{N/4}\). The first finite bound on total variation is \((N-1)(N-2)(r-q^2)\) for \(0\le p<1\). A second bound is \(64\lambda^2 d^{3/2}/\sqrt N\) when \(\lambda\ge1\) and \(4\lambda^4d^3/N\le1/1024\). [Exact square inventory](growing-omission-law/Green51BinaryOmissionPairLaws.lean) · [Finite event bound](growing-omission-law/Green51FullOmissionDiscrepancy.lean) · [Growing-mean estimate](growing-omission-law/Green51MesoscopicOmissionRate.lean)

To replace one missing-direction indicator by an independent mark, take a test \(f\) with values in \([0,1]\) and write \(\Delta_i f(S)=f(S\cup\{i\})-f(S)\). Both \(2|S|+\Delta_i f(S)\) and \(2|S|-\Delta_i f(S)\) increase under inclusion. Harris's inequality therefore bounds the error at this replacement by twice the sum of covariances with the preceding marks. Two different directions partition the cube into four-point cells. The exact cell inventory gives the two probabilities used in the bound. [Harris, 1960](https://doi.org/10.1017/S0305004100034241) · [Covariance comparison](growing-omission-law/Green51BernoulliMarkComparison.lean) · [Earlier four-point inventory](uniform-slice-spectrum/Green51SliceWeightProducts.lean)

Christofides and Markström studied diameter thresholds for random Cayley graphs. Godbole, Lim, Lyzinski and Triantafillou used Poisson approximation for random additive bases. Arratia, Goldstein and Gordon developed total variation bounds for dependent rare-event processes. The earlier balanced-colouring result fixes the limiting mean of the missing-site count and imposes exact colour sizes. The estimate here concerns one Bernoulli sample and retains the locations of a growing set of missing sums. Green's pinned problem asks for an extremal affine-dimension guarantee. [Random Cayley graphs](https://arxiv.org/abs/1108.3547) · [Random additive bases](https://arxiv.org/abs/1110.1745) · [Dependent point processes](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf) · [Balanced omissions](BALANCED-OMISSION-PROCESS.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

An independent exact count enumerated all 65,808 possible samples in dimensions two through four. At six rational inclusion probabilities it checked 774 pair probabilities and 18 total variation bounds. In dimension four at \(p=1/3\), the exact distance is approximately \(0.889\).

Independent qualification checked 329 notebook source hashes and 332 kernel objects. There were 1 prior dependency-closed receipts and 331 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 41 new declarations and 1170 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51GrowingOmissionLaw
~~~
