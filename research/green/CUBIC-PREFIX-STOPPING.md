# Waiting for the first cubic graph cover

Let \(K=\mathbb F_{2^m}\) with \(m\ge2\). In row \(i\) choose \(u_i\) uniformly from \(K^\times\) and \(b_i\) uniformly from \(K\), independently across rows. The constant \(z_i\) may be prescribed arbitrarily. Let \(T\) be the first number of rows for which the union of the individual graph sumsets covers every point of \(K^2\) with nonzero first coordinate. The row polynomial is \(u_i x^3+b_i x^{2^e}+z_i\).

For \(e=2\), the expected number of rows is
\[
\mathbb E T =
\begin{cases}
2m+1+o(1),&m\ \text{even},\\
2m+\displaystyle\sum_{k=1}^{\infty}\frac{1}{2^k-1}+o(1),&m\ \text{odd}.
\end{cases}
\]
The odd-dimensional correction is approximately \(1.60669515\). Both limits hold along every growing sequence of fields of the specified parity and every choice of constants. The exponent may also vary with the field provided \(s\mapsto s^{2^{e+m}-3}\) maps \(K^\times\) onto itself. [Expected cover time](cubic-prefix-stopping/Green51CubicPrefixMeanLaw.lean)

For every finite horizon \(N\), the Lean proof counts the first successful prefix, with value \(N\) if all earlier prefixes fail. The uniform mean of this statistic is exactly the sum of the first \(N\) failure probabilities. These means converge to the value used above. If \(P(n)\) is the probability of success after \(n\) rows, then \(1-P(2m+b)\le 2^{-b}\) for \(b\ge0\) and \(P(2m-1-b)\le2^{-b}\) for \(0\le b<2m\). This controls both tails uniformly as the field grows. [Finite uniform samples](cubic-prefix-stopping/Green51CubicFirstSuccessfulPrefix.lean) · [Expectation and tail bounds](cubic-prefix-stopping/Green51CubicExpectedCoverTime.lean)

In even dimension, let \(C(c)\) denote the limiting cover probability with \(2m+c\) rows. The recursion for missing a specified nonzero vector gives \(C(-b)+C(b+1)=1\) for every \(b\ge0\). Reflection cancels the positive and negative tails in the expectation and leaves exactly one row. [Reflection](cubic-prefix-stopping/Green51CubicLimitReflection.lean) · [Centered sum](cubic-prefix-stopping/Green51EvenCubicWaitingLimit.lean)

In odd dimension the limit is governed by the time to obtain a full-rank binary matrix. For \(L(b,d)=\prod_{k=1}^d(1-2^{-b-k})\), the identity
\[
\sum_{b=0}^{B}(1-L(b,d))=\sum_{k=1}^{d}\frac{L(B,k)}{2^k-1}
\]
already holds at every finite \(B,d\). Taking limits gives the series above. The expected waiting time for random linear combinations to achieve full rank is classical. The graph argument identifies which parity has that delay. [Finite identity](cubic-prefix-stopping/Green51FiniteRankWaitingSum.lean) · [Series limit](cubic-prefix-stopping/Green51BinaryRankWaitingLimit.lean) · [Chatzigeorgiou and Tassi, decoding delay and finite deadlines](https://eprints.lancs.ac.uk/84675/13/VT_2016_01329_AcceptedVersion.pdf)

An independent enumeration used the graph sumsets directly. Over four field elements it visited 140 sets of uncovered points and obtained the exact mean \(57/11\). Over eight elements it visited 2,796 such sets and obtained \(88636399/11936925\). For both fields the capped means and the conditional remaining waiting times recovered the same total at all 13 tested horizons. The unrestricted Green 51 problem remains open. [Fixed-offset probability law](CUBIC-MATRIX-PROFILE.md)

Independent qualification checked 638 notebook source hashes and 641 kernel objects. There were 626 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 11 new modules matched independently compiled objects byte for byte. All 49 new declarations and 2145 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CubicPrefixMeanLaw
~~~
