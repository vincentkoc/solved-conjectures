# Chord turn and the Heilbronn triangle minimum

Let a cyclic tour visit $n\ge3$ distinct points of a finite planar set $S$, all inside the closed unit disk. The tour may cross itself and may omit points of $S$. Write $u_i$ for the unit direction of edge $i$, $s_i=\lVert u_{i-1}-u_i\rVert$, $C=\sum_i s_i$, and $t=C/n$. Let $V$ be the mean of $(s_i-t)^2$. For $D$ equal to the minimum unsigned area over **all** distinct triples of $S$, the finite bounds are
```math
4D^2\le t^6\left(1-\frac{t^2+V}{4}\right),
\qquad 2n^3 D\le C^3.
```
In particular, $n^2D\ge c$ forces $C^3\ge 2cn$ in every such order. These statements use the original [Erdős 507 minimum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/507.lean). The unrestricted asymptotic upper bound in [Green 77](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/77.lean) was disproved by the [OpenAI power improvement](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), with an [OMA host comparison](https://github.com/lefttosolve2/open-math-agents/pull/9653).

For the perimeter $P$, summation by parts gives $P=\sum_i\langle p_i,u_{i-1}-u_i\rangle\le C$. If $h_i=u_{i-1}-u_i$ and $\widehat h_i$ denotes its normalization (zero at zero), the same calculation gives
```math
\sum_i s_i\lVert p_i-\widehat h_i\rVert^2\le 2(C-P).
```
This estimate holds for any finite closed polygonal tour in the unit ball of a real inner product space. Chakerian’s closed-curve inequality relates length, containing radius and total curvature. [Chakerian, *An inequality for closed space curves*](https://msp.org/pjm/1962/12-1/pjm-v12-n1-p06-p.pdf)

For the ordered triangle at $i$, the square of twice its area equals $\ell_{i-1}^2\ell_i^2s_i^2(1-s_i^2/4)$, where $\ell_i$ is the length of edge $i$. AM–GM gives the stronger factor $(P/n)^4t^2$ in place of $t^6$. The smallest ordered triangle bounds the all-triples minimum from above. For regular roots of unity taken with any nonzero winding step, every ordered triangle attains the ordered formula exactly. A unit step modulo $n$ gives an injective tour. A crossing star can have a smaller triangle elsewhere among the vertices. Gronchi and Longinetti treat the smallest ear of a convex polygon normalized by its area. Trela treats the smallest vertex triangle in fixed convex containers. [Gronchi and Longinetti](https://doi.org/10.1007/s00454-007-9010-5) · [Trela](https://arxiv.org/abs/2611.33233)

Lean 4.33.1 independently rebuilt and kernel-replayed eight modules. All 40 named axiom reports used only standard Lean axioms. The host comparison checks the original minimum, the supremum defining $\alpha(n)$ and the pinned asymptotic statement. The finite checks included 322 coprime regular windings and 660 further orders, including collinear runs. From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Green77HeilbronnTurnBudget Green77RegularStarEars)`.
