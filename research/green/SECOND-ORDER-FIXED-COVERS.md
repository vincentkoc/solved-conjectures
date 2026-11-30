# The sharp fixed-centre covering window across finite abelian groups

Choose a uniform \(k\)-element subset \(A\) of a finite abelian group \(G\). A set of centres \(T\) is prescribed before sampling. For fixed \(c\in\mathbb R\), put
\[
  M_c(k)=\lfloor k(\log k-\log\log k+c)\rfloor,\qquad F(c)=\exp(-\exp(-c)).
\]
For every \(\varepsilon>0\) and all sufficiently large \(k\), the following two statements hold.

* For **every** finite abelian group of order \(N\ge k^2\) and every fixed \(T\) with \(|T|\le M_c(k)\), the probability of \(A+T=G\) is less than \(F(c)+\varepsilon\).
* There is a **cyclic** group of order \(N\) with \(\lfloor\sqrt N\rfloor=k\), and a fixed \(T\) of size at most \(M_c(k)\), for which the success probability exceeds \(F(c)-\varepsilon\).

The upper and lower bounds therefore determine the best success probability across critical group orders for **every large sample size**. In particular, fix \(0<\rho<1\). Let \(t_\rho(k)\) be the least centre budget achieving success probability at least \(\rho\) in **some** finite abelian group with \(\lfloor\sqrt{|G|}\rfloor=k\). Then
\[
 \frac{t_\rho(k)}{k}-\log k+\log\log k
 \longrightarrow -\log(-\log\rho).
\]
This sharpens the first-order fixed-confidence estimate when the ambient group may be chosen. The cyclic witnesses have composite orders. The matching limit for any prescribed sequence of prime orders and Green's original question with centres chosen after sampling are separate problems. [Envelope and quantile](Green39OptimalFixedConfidence.lean) · [Uniform upper bound and cyclic witness](Green39CouponWindow.lean) · [First-order estimate](FIXED-AND-ADAPTIVE-CENTRES.md) · [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean)

## Comparing the two sampling models

For an increasing event \(P\), its uniform-slice probability increases with the cardinality. Counting extensions between adjacent slices proves this directly. Independent sampling with inclusion probability \(p\) is the binomial mixture of these slices. If \(Np\ge k+D\) for \(D>0\), the probability on the \(k\)-slice is at most the independent probability plus \(Np(1-p)/D^2\). For \(Np\le k-D\), the same error bounds the opposite comparison. The finite variance used here is obtained by evaluating quadratic functions of the sample size. [Slice monotonicity](Green39MonotoneSlices.lean) · [Cardinality moments](Green39CardinalityMoments.lean) · [Shifted comparisons](Green39ShiftedSliceComparison.lean)

Take \(D=k/(\log k)^2\). For the upper bound, Newman's independent-sampling estimate gives \(\exp[-(N/m)(1-p)^m]\) for a prescribed \(m\)-element template. Enlarging templates to the budget and comparing with \(N=k^2\) gives a uniform upper bound over \(N\ge k^2\). At the indicated window \((N/m)(1-p)^m\) tends to \(e^{-c}\) at the smallest order, and the variance error vanishes. The closed form \(F\) is the classical coupon-collector distribution. Falgas-Ravry, Larsson and Markström give a first-order bounded-size lower bound for independent structured coupons in Theorem 3.3(iii). [Structured coupon collectors](https://arxiv.org/pdf/1601.04455#page=10) · [Newman](https://doi.org/10.1307/mmj/1028999851) · [Bollobás–Janson–Riordan, Remark 4.3](https://arxiv.org/pdf/0910.3815#page=10) · [Erdős–Rényi](https://real.mtak.hu/201134/) · [Rare-cell limits](Green39RareCellLimit.lean) · [Shifted rates](Green39ShiftedCouponRates.lean)

## Cyclic witnesses at every size

For \(M=M_c(k)\) take \(b=\lceil k^2/M\rceil\), \(m=\lceil k^2/b\rceil\), and \(N=bm\). Eventually \(m\le M\) and \(k^2\le N<(k+1)^2\). Use the kernel of reduction from \(\mathbb Z/(bm)\) to \(\mathbb Z/b\) as the \(m\)-element template. Its translates cover exactly when every quotient class contains a sample point. Under independent sampling this has probability \((1-(1-p)^m)^b\), since the quotient fibres are disjoint. Both shifted means \(k\pm D\) have the same limit. These choices of the two ceilings realize the coupon window without passing to a subsequence. [Disjoint cells](Green39DisjointHitLaw.lean) · [Quotient law](Green39QuotientHitLaw.lean) · [Finite bounds](Green39SecondOrderTemplates.lean) · [Rounding the cyclic order](Green39CriticalSubgroups.lean) · [Window scale](Green39CouponWindowScale.lean) · [Integer budgets](Green39CouponWindowOrders.lean)

## Verification

Lean 4.33.1 independently replayed 13 new modules with 32 named axiom reports. The dependency closure reused 77 previously replayed modules with 141 reports. A separate elaboration compared the statement with the pinned source and audited six declarations. Each named theorem uses only standard axioms. The source audit covered 282 upstream files and 1,405 object components.

Independent exact enumeration over eleven finite group presentations checked 1,791,488 sample–template pairs, 27,168 monotonicity steps, 84,096 shifted-sampling comparisons and 228 subgroup laws. Another 79,968 critical-order choices checked the two ceilings and the integer square root. The duplicate check covered DeepMind, Left to Solve and Open Math Agents. Burntgogi's separate one-percent disproof allows adaptive centres. Codex assisted with formalization and verification. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [One-percent disproof](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [Replay instructions](../README.md#replay)
