# Downward gaps between sums of two squares near the axis

The first greedy coordinate \(a=\lfloor\sqrt X\rfloor\) gives a uniform gap smaller than \(2\sqrt2\,X^{1/4}\) for every real \(X\ge1\). Even if the first coordinate can vary over a growing interval and the second is unrestricted, the leading coefficient remains sharp. For each real \(\gamma<2\sqrt2\) there are arbitrarily large **integer** endpoints \(X=U^2-1\) such that
\[
 X-(a^2+b^2)>\gamma X^{1/4}
 \qquad
 \left(1\le U-a\le\frac{\log X}{2\log\log X},\quad a,b\in\mathbb N,\quad a^2+b^2\le X\right).
\]
The theorem includes the displayed window width with coefficient \(1/2\). Its optimal width and Green's question for arbitrary pairs of coordinates remain open here. [Pinned Green 66](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/66.lean)

## Finite witness

Fix integers \(D\ge4,\ H\ge1\). Put \(M=2(DH)D(H^4+2)\). Simultaneous Dirichlet approximation applied to \(M\sqrt j\) for \(1\le j\le H^2\) gives \(1\le q\le(4DH)^{H^2}\) and integers \(z_j\) within \(1/(4DH)\) of \(T\sqrt j\), where \(T=Mq\). With \(W=D(H^4+2)q\), define the integer \(U\) by \(2U=T^2-4W\) and set \(X=U^2-1\). On row \(a=U-j\) the available squared radius is
\[
 R_j=T^2j-4jW-j^2-1.
\]
The shift puts \(R_j\) below \(z_j^2\), with \(R_j-(z_j-1)^2\ge(2-6/D)T\). Every admissible second square obeys that same deficit. Since \(T\ge\sqrt2\,X^{1/4}\), taking \(D\) large gives any coefficient below \(2\sqrt2\).

The witness satisfies \(U\ge H^2+1\) and \(X\le[M(4DH)^{H^2}]^4\). For fixed \(D\) and all sufficiently large \(H\), the logarithmic estimate gives \(\log X/2\le H^2\log\log X\). Thus the obstructed rows include every integer row in the stated window. The matching upper estimate takes the integer part of the square root of the residual on the first row.

## Sources and verification

Bambah and Chowla established the classical fourth-root gap estimate. Shiu discusses the greedy construction in the upward orientation, including a single-row obstruction at his Theorem 2 and moving offsets in Hypothesis H. The theorem here concerns simultaneous failure below an integer endpoint with a growing number of choices for the first coordinate. The upstream elementary upper-bound work addresses the unrestricted interval with a fixed constant. [Shiu, “On a result of Bambah and Chowla”](https://math.colgate.edu/~integers/t48/t48.pdf) · [DeepMind upper-bound work](https://github.com/google-deepmind/formal-conjectures/pull/7423)

`Green66ExpandingShoulderObstruction.witness` gives the finite bounds. `Green66SharpAxisWindows.obstruction` gives the growing window and `Green66GreedyUpperCoefficient.greedy` gives the matching upper coefficient.

From the notebook root set `runner="$PWD/scripts/replay-research"`, then run `(cd "$FC" && lake env python3 "$runner" Green66SharpAxisWindows)` in the documented pinned environment. Lean 4.33.1 independently recompiled all eight modules and kernel-replayed the exact objects. The 20 named axiom reports used axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the original real endpoint, interval, natural squares and fourth power. The source inventory covered 282 pinned upstream sources and 1,410 object components. Replay SHA-256 `c6aa6a240b591a16c70521c90d7cb7074a65ada92150c249075b9104553aa78d`.