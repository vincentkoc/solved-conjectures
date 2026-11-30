# Identifying a hidden hyperplane inside a binary sumset

Given \(A\subseteq\mathbb F_2^d\), let \(Z\) count the affine hyperplanes contained in \(A+A\). When \(Z>0\), choose one of them uniformly and sample \(h\) independent uniform points from it. The observer knows \(A\) and sees the samples. Unique identification means precisely one of the \(Z\) hyperplanes contains every sampled point. [Physical experiment](sumset-hyperplane-identification/Green51UniqueRecoveryProbability.lean)

Suppose \(A+A\ne\mathbb F_2^d\). Then \(Z+1=2^m\) for an integer \(m\). For any integer \(c\ge0\), draw \(h=m+c\) samples. The probability of unique identification is exactly
\[
  \prod_{j=1}^{m-1}(1-2^{-c-j}).
\]
This uses only the observed count \(Z\) to choose the sample size. A single surviving hyperplane gives the empty product \(1\). For any \(h\ge1\), the optimal probability of guessing the chosen hyperplane is \(2^h(1-V_h)/Z\), where \(V_h\) is the total variation distance of the hidden-hyperplane tuple from an independent uniform ambient tuple. A decoder attaining this probability chooses one consistent hyperplane whenever there is one. [Unique identification](sumset-hyperplane-identification/Green51ObservableHyperplaneBudget.lean) · [Optimal decoder](sumset-hyperplane-identification/Green51HyperplaneBayesSuccess.lean)

For the random-set statement, take independent point density \(p_d\) and let \(\lambda_d=(2^d-1)(1-p_d^2)^{2^{d-1}}\) be the expected number of missing nonzero sums. Suppose \((\lambda_d-d)/\sqrt d\to x\) for a fixed real \(x\). Conditional on \(Z>0\), take \(\lfloor\log_2(Z+1)\rfloor+c\) samples. The probability of unique identification tends to
\[
   \prod_{j=1}^{\infty}(1-2^{-c-j}).
\]
The conditional success probability for the observed \(A\) itself converges in probability to the same constant. At \(c=0\) this is approximately \(0.288788\), and two extra samples increase it to approximately \(0.770102\). The limit holds throughout the critical window. [Conditional concentration](sumset-hyperplane-identification/Green51ConditionalIdentificationLimit.lean) · [Mean success](sumset-hyperplane-identification/Green51AdaptiveFlatIdentification.lean)

Fix a missing point \(w\). Each surviving hyperplane corresponds to a nonzero normal in the space annihilating all differences of the missing points from \(w\). Restricting the \(h\) translated observations to this normal space gives a uniform binary linear map under ambient sampling. A tuple has exactly one consistent hyperplane when the all-ones vector has exactly one preimage. Counting injections through each nonzero target vector and weighting by the hidden-hyperplane likelihood gives the finite product. The full-rank product for a uniform binary matrix is classical. Fulman and Goldstein give quantitative results for its rank distribution. [Uniform evaluations](sumset-hyperplane-identification/Green51UniformEvaluationRows.lean) · [Counting pointed injections](sumset-hyperplane-identification/Green51FixedSignalIncidence.lean) · [Fulman and Goldstein](https://doi.org/10.1214/13-AOP889)

Independent exact enumeration made 1,438 comparisons of optimal and unique identification probabilities across 261 nonfull configurations with surviving hyperplanes. The pinned extremal questions of Green 51 and Green 53 remain open.

Independent qualification checked 483 notebook source hashes and 486 kernel objects. There were 443 prior dependency-closed receipts and 43 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 46 new declarations and 1611 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51AdaptiveFlatIdentification
~~~
