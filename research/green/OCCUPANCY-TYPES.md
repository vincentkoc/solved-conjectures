# Sharp probabilities for representation histograms

Let \(G\) be a finite group of order \(ab\). Fix an \(a\)-element summand \(A\) and draw \(B\) uniformly from the \(b\)-element subsets. Write \(r_B(x)\) for the number of pairs \((v,u)\in B\times A\) with \(v+u=x\). Let \(P_A(\mu)\) be the probability that the fraction of elements with \(r_B(x)=j\) is exactly \(\mu_j\), simultaneously for all \(j\).

For a fixed finitely supported rational probability vector \(\mu\) of mean one, put
\[
 D=\sum_{\mu_j>0}\mu_j\log\frac{\mu_j}{e^{-1}/j!}.
\]
For every \(\varepsilon>0\), all sufficiently large \(a,b\) satisfy \(P_A(\mu)\le e^{-b(D-\varepsilon)}\), uniformly in \(G,A\). For \(G=H\times K\) and \(A=H\times\{0\}\), the reverse bound \(P_A(\mu)\ge e^{-b(D+\varepsilon)}\) holds whenever \(|H|=a\), \(|K|=b\) and all \(b\mu_j\) are integral. The two parameters may grow at arbitrary relative speeds. For example, half the elements missing and half represented twice has exponent \(1-\tfrac12\log 2\), attained along every sufficiently large even sample size. [Joint theorem and example](occupancy-types/Green51OccupancyTypes.lean) · [Integral realization](occupancy-types/Green51ReplicationOfTypes.lean)

There is a finite upper bound even before the Poisson approximation. Put \(p=1/a\), \(\nu_j=\binom aj p^j(1-p)^{a-j}\) and \(M=\binom{ab}{b}p^b(1-p)^{ab-b}\). For \(a\ge2\), the regular incidence bound for translates, applied with \(f(j)=\mu_j/\nu_j\), gives
\[
 P_A(\mu)\, M\,\exp\{b D(\mu\Vert\nu)\}\le 1 .
\]
Stirling's estimate gives \(1/M=O(\sqrt b)\) with an absolute constant independent of \(a\). Each \(\nu_j\) tends to \(e^{-1}/j!\) as \(a\) grows. The finite support of the profile allows passage to the limit term by term. [Finite entropy inequality](occupancy-types/Green51FiniteTypeEntropy.lean) · [Conditioning cost](occupancy-types/Green51ConditionedTypeBound.lean) · [Poisson limit](occupancy-types/Green51LocalPoissonEntropy.lean)

The subgroup example gives an exact formula. Set \(m_j=b\mu_j\). Choosing the sizes of the \(b\) columns and then their elements gives
\[
 \#\{B:\operatorname{profile}(B)=\mu\}
   =\frac{b!}{\prod_j m_j!}\prod_j\binom aj^{m_j}.
\]
Consequently, \(P_A(\mu)M\exp\{bD(\mu\Vert\nu)\}\) is exactly the multinomial probability of counts \(m_j\) under the empirical probabilities \(m_j/b\). Only the number of occupied multiplicities enters the polynomial loss in the lower bound. [Exact enumeration](occupancy-types/Green51ProductTypeEnumeration.lean) · [Likelihood identity](occupancy-types/Green51SharpProductEntropy.lean) · [Polynomial bound](occupancy-types/Green51EmpiricalMassPolynomial.lean)

The likelihood argument uses Finner's generalized Hölder inequality through the notebook's translate partition bound. Multinomial type estimates and the classical independent-ball occupancy model have an established literature. The formal statements above concern a uniformly sampled subset without replacement and translates of any prescribed group summand. Green 51's affine-dimension question remains open. [Finner](https://doi.org/10.1214/aop/1176989534) · [Csiszár, *The Method of Types*](https://iest2.ie.cuhk.edu.hk/~whyeung/post/manuscript/06_SAEP/method%20of%20types.pdf) · [Dupuis, Nuzman and Whiting](https://arxiv.org/abs/math/0410174) · [Translate partition theorem](NEAR-TILING-MENUS.md)

Independent exact arithmetic checked 9,632 finite relative entropy bounds, 50,069 words and 29 multiplicity identities. A separate product-group enumeration counted 388,116 samples, checked all 105 resulting profile counts, and verified 210 tilted probability identities at two rational sampling parameters.

Independent qualification checked 33 notebook source hashes and 36 kernel objects. There were 13 prior dependency-closed receipts and 23 fresh checks, including both pinned host modules and the literal comparison. The 20 new modules matched independently compiled objects byte for byte. All 87 new declarations and 142 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51OccupancyTypes
~~~
