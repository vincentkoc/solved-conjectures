# Cubic graph covers at the critical number of graphs

Let \(K=\mathbb F_{2^m}\), \(q=2^m\), and \(m\ge2\). Independently in each of \(n\) rows choose \(u_i\) uniformly in \(K^\times\) and \(b_i\) uniformly in \(K\). For prescribed constants \(z_i\), let \(\Gamma_i\) be the graph of \(u_ix^3+b_ix^{2^e}+z_i\). Write \(P\) for the probability that the union of the sumsets \(\Gamma_i+\Gamma_i\) contains every point of \(K^2\) whose first coordinate is nonzero.

At \(n=2m-1\) the parity of \(m\) changes the answer even with the same exponent \(e=2\). In odd dimension, \(P\le2/q\). In even dimension, \(P\ge7/32-4/q\) for every \(e\). Increasing the even-dimensional row count to \(2m\) gives \(P\ge3/8-4/q\). These finite bounds are uniform in the constants \(z_i\). [Probability bounds](critical-cubic-parity/Green51CriticalCubicParityWindow.lean)

The omission condition is a linear trace equation in \((s,t)\), with \(s\) restricted to a multiplicative power orbit. At \(e=2\), the power exponent is \(4(q-1)+1\), so this orbit consists of every nonzero \(s\). In odd dimension the target is zero. If \(n<2m\) and the graphs cover, the nontrivial kernel must contain \((0,t)\) for some \(t\ne0\). For a specified nonzero \(t\), each independent row satisfies its vertical trace constraint with probability at most \(1/2\). This gives the general bound \((q-1)2^{-n}\) whenever the power orbit is full. [Trace criterion](critical-cubic-parity/Green51CubicAffineTraceFibre.lean) · [One-row probability](critical-cubic-parity/Green51VerticalTraceCost.lean) · [Full orbit at exponent two](critical-cubic-parity/Green51OddCubicCriticalCutoff.lean)

In even dimension the target is the vector of ones. An odd-cardinality set of rows whose two normalized coefficients both sum to zero certifies coverage. With \(A=q(q-1)\), \(L=2^{n-1}-n\), and \(n\ge2\), the first two terms of inclusion–exclusion give \(P\ge(L/A)(1-q/A)-(L/A)^2/2\). At the two row counts above, \(L/A\) tends to \(1/4\) and \(1/2\), respectively. [Odd witness bound](critical-cubic-parity/Green51EvenCriticalCoverage.lean) · [Finite offsets](critical-cubic-parity/Green51EvenCubicCriticalCutoffs.lean)

A finite check computed 15 exact cover distributions directly from graph sumsets in field orders 4 and 8. Grouping repeated intersection states counted 1,029,816,022 labelled families and gave the same probabilities as the trace model. The [two-coefficient transition](RANDOM-CUBIC-TRACE-WINDOW.md) gives a dimension-independent estimate away from this scale. The unrestricted Green 51 problem remains open.

Independent qualification checked 287 notebook source hashes and 290 kernel objects. There were 275 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 22 new declarations and 932 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CriticalCubicParityWindow
~~~
