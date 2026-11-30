# Variance of a random graph sumset

Let \(f:X\to Y\) be a uniformly chosen function between binary vector spaces of orders \(S\) and \(Q\). Write \(A\) for its graph and \(D=|A+A|/(SQ)\). Whenever \(S,Q\to\infty\) with \(S/Q\to c\in(0,\infty)\),
\[
   Q^2\operatorname{Var}(D)\longrightarrow
   C(c)=\frac{p(1-p)-(c/2)p^2}{c}+\frac{c}{4}p^2,\qquad p=e^{-c/2}.
\]
The constant is strictly positive. The standard deviation of the double density is therefore asymptotic to \(\sqrt{C(c)}/Q\). Any additive chart sending the ambient cube to \(X\times Y\) gives the same law. In particular \(C(1)=e^{-1/2}-5e^{-1}/4\) and \(C(2)=(e^{-1}-e^{-2})/2\). The earlier graph result bounded the density variance by \(1/Q\). [Original graph theorem](graph-double-covariance/Green51GraphDoubleCovariance.lean) · [Positivity](graph-double-covariance/Green51AspectVarianceLaw.lean) · [Earlier bound and expectation](TYPICAL-GRAPH-DOUBLES.md)

## Exact finite identity

Suppose \(S=4r\) and \(Q\ge2\). Put
\[
 p_1=(1-1/Q)^{2r},\qquad
 p_2=(1-2/Q)^{2r},\qquad
 p_4=\left(\frac{(Q-1)^4+Q-1}{Q^4}\right)^r .
\]
Then
\[
 Q^2\operatorname{Var}(D)
 =\frac{(S-1)Q}{S^2}\bigl[p_1(1-p_1)+(Q-1)(p_2-p_1^2)\bigr]
  +\frac{(S-1)(S-2)}{S^2}Q^2(p_4-p_1^2).
\]
In one nonzero input direction, the \(S/2\) unordered edges are disjoint. This gives the single-output and two-output avoidance probabilities \(p_1,p_2\). Daemen and Rijmen derive the single-entry binomial law for a random vector Boolean function in Lemma 3.3. [Finite variance identity](graph-double-covariance/Green51GraphDensityVariance.lean) · [Daemen and Rijmen](https://cs.ru.nl/~joan/papers/JDA_VRI_Stat_2007.pdf)

Two distinct nonzero input directions partition the domain into four-point squares. Within each square, translate its four output values so that avoiding the two prescribed differences means assigning unequal colours to adjacent vertices. There are \((Q-1)^4+(Q-1)\) such assignments. Different squares use disjoint function values. This gives \(p_4\) uniformly in both output labels, even when they coincide. The covariance within one direction is negative, and that between different directions is positive. Both contribute to the limiting variance. [Square coordinates](graph-double-covariance/Green51BinaryDirectionSquares.lean) · [Joint avoidance](graph-double-covariance/Green51TwoRowAvoidance.lean) · [Covariance limits](graph-double-covariance/Green51CovarianceScaleLimits.lean)

Finite enumeration checked all 70,160 functions for \((S,Q)=(4,2),(4,4),(4,8),(8,2),(8,4)\). In each case the three avoidance counts and the variance obtained directly from the cardinalities of the graph doubles agreed with the formulas. The probability space weights functions equally. The unrestricted extremal question in Green 51 remains open.

Independent qualification checked 321 notebook source hashes and 324 kernel objects. There were 303 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 60 new declarations and 1142 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51GraphDoubleCovariance
~~~
