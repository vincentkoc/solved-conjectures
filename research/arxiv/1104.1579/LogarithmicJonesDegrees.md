# Reducible Jones polynomials below a moving logarithmic degree

For odd $t\ge3$, write $P_{t,j}(x)=2(2^t+1)/3+x+\cdots+x^j$, with $j\ge1$. Count pairs $(j,t)$ for which $t\le T$, $j\le J$, and $P_{t,j}$ is reducible over $\mathbb Q$. The number $N(J,T)$ of these pairs satisfies
\[
 N(J,T)\le 288(1+\lfloor\log_2 T\rfloor)(J+2)^2\,2^J.
\]
The estimate includes factors of every degree, without any coprimality condition on $j$ or on the coefficient. In degree $j$ alone the bound is $144(1+\lfloor\log_2 T\rfloor)(j+2)^2\,2^j$. [Parameter and degree counts](CunninghamJonesLogarithmicDegrees.lean) · [Polynomial and parameter](CunninghamJonesSmallFactorData.lean)

Put $L_t=\lfloor\log_2t\rfloor$ and
\[
 f(t)=\max\{0,L_t-4(1+\lfloor\log_2(L_t+2)\rfloor)\}.
\]
For all sufficiently large $T$, the number of reducible pairs with $t\le T$ and $1\le j\le f(t)$ is at most $4608T/(L_T+2)$. Each exceptional parameter contributes at least one pair. Hence among odd parameters, the proportion having a reducible polynomial anywhere up to their own cutoff tends to zero. The fixed-height form has constant 288. For every positive integer $n$, eventually $N(J,T)^n\le T$ simultaneously for $2nJ\le L_T$. [Moving cutoff](CunninghamJonesMovingDegreeCutoff.lean) · [Uniform estimates](CunninghamJonesLogarithmicBudget.lean)

## A finite partition of the limiting roots

The polynomial $3(x-1)P_{t,j}(x)$ converges coefficientwise in the 2-adic field to $H_j(x)=3x^{j+1}-x-2$. The polynomial $H_j$ is separable. A bound on its Sylvester determinant supplies a precision $e$ such that $2^e$ does not divide its resultant with its derivative. Every root in the algebraic closure of $\mathbb Q_2$ has norm at most 1. [Limiting form](CunninghamJonesFactorPerturbation.lean) · [Separability](CunninghamJonesLimitingDiscriminant.lean) · [Determinant estimate](CunninghamJonesDiscriminantSize.lean) · [Integral evaluations](CunninghamJonesDyadicEvaluations.lean)

In a reducible specialization, write $(x-1)P_{t,j}=AB$ with $A$ the monic factor having smaller absolute constant in a nontrivial factorization of $P_{t,j}$. Its constant $c=|A(0)|$ satisfies $c^2\le2^t$ and $2^{t-2}\le c^{j+1}$. At a limiting root, once $t$ is large enough, precisely one of $A$ and $B$ has norm greater than $2^{-e}$. Record the degree of $A$ and the subset of limiting roots where $A$ exceeds that threshold. There are at most $(j+2)2^{j+1}$ records. [Factor choice](CunninghamJonesSmallFactorData.lean) · [Separation at a root](CunninghamJonesRootPartitions.lean)

Suppose two parameters $t<u$ give the same record. At each limiting root the sum $A_t+B_u$ has norm greater than $2^{-e}$. Multiplying over the roots bounds the valuation of the mixed resultant $\operatorname{Res}(A_t,B_u)$. The Sylvester adjugate then forces $A_t(0)$ and $A_u(0)$ to agree to high precision. If $4(j+1)(u-t)<t$, the size bounds give equality of their absolute constants. This common constant divides both Jones coefficients. The coefficient relation forces $t-2<(j+1)(u-t+1)$, contradicting the parameter and size bounds in the late range. Partition each dyadic interval for $t$ into $8(j+1)$ bins and count records within each bin. [Root product](CunninghamJonesRootProduct.lean) · [Mixed resultant](CunninghamJonesMixedResultants.lean) · [Constant lift](CunninghamJonesDyadicFactorLifts.lean) · [Divisor gap](CunninghamJonesFactorParameterGap.lean) · [Counting bins](CunninghamJonesRootMaskPacking.lean)

Jones's Conjecture 4.1 predicts a complete list of reducible degrees at each parameter. The bounds here allow exceptional parameters and degrees beyond the cutoff. The pinned DeepMind declarations ask instead for infinitely many integer prime chains of every exact length, which remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Earlier coprime-degree count](https://github.com/vincentkoc/solved-conjectures/pull/553) · [Earlier rational-root count](https://github.com/vincentkoc/solved-conjectures/pull/926)

The live DeepMind source matched the pinned integer-chain declarations. The DeepMind issue and PR search located the integer-chain formalization. Open Math Agents returned ancillary OEIS and Erdős items. The six matching Left to Solve records concerned three OEIS sequences and three nested integer-chain subclaims. The personal notebook also treats a prime-power coefficient family and bounded factor degrees for chains from a linear seed. These have different coefficients or different degree quantifiers from the count above. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Prime-power coefficients](https://github.com/vincentkoc/solved-conjectures/pull/235) · [Bounded factors](https://github.com/vincentkoc/solved-conjectures/pull/349)

Independent factorization multiplied back all 820 cases for odd $3\le t\le83$ and $1\le j\le20$. Nine diagonal cases were reducible. The mixed-resultant check on split integral models covered 4,688 pairs of root partitions, including 238 equal partitions. These finite calculations check the formulas used in the proof.

Lean 4.33.1 rebuilt and independently kernel-replayed 26 notebook modules. All 127 axiom reports, including the 62 named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. Six reports were axiom-free. All 282 recursively resolved Formal Conjectures sources matched the pinned blobs, including the umbrella imports.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesMovingDegreeCutoff)
~~~

Codex assisted with the formalization.
