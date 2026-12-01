# Two possible row counts for the first adaptive cubic correction

In \(K=\mathbb F_{2^m}\), sample independent pairs \((a,b)\) uniformly from \(K^\times\times K\). A row is the self-sumset of the graph of \(x\mapsto ax^3+bx^{2^e}+c\). After each prefix, ask whether one more graph can leave **any prescribed subset of the surviving labels**. Its leading coefficient can be prescribed in advance. The correcting shear may depend on the prefix and the subset. The constant terms have no effect. The labels lift to actual missing nonvertical points by \((x,y)\mapsto(x^{2^{e+m}-3},y/x^3)\).

Put \(q=2^m\), \(H=(K^\times)^{2^{e+m}-3}\), \(h=|H|\) and \(\epsilon=h/q+\sqrt q/h\). Suppose \(m\to\infty\) and \(h/q\to0\). One can choose an integer \(m\le n\le2m\) for which the first prefix admitting every correction belongs to \(\{n-1,n\}\) with probability tending to one. Its location has the following calibration for all sufficiently large \(m\).

\[
\frac{7}{16}\log(1/\epsilon)
\ \le\ qh\,2^{-n}\ \le\
\frac{7}{8}\log(1/\epsilon).
\]

After \(n\) sampled graphs, adding any fixed number of further uniform graphs still covers all nonvertical points with probability tending to zero. The theorem also supplies an explicit sequence of binary Galois fields satisfying both limits. [Stopping law and explicit fields](two-row-repair-window/Green51AdaptiveRepairConcentration.lean) · [Two prefix probabilities](two-row-repair-window/Green51TwoRowRepairWindow.lean)

For a given prefix, every subset is attainable precisely when the first coordinates of its surviving labels are linearly independent over \(\mathbb F_2\). To see necessity, compare a shear retaining every survivor with a shear deleting one specified survivor. Their trace difference reads off that survivor's coordinate. Independence also makes the property persist under additional graphs. [Rank criterion](two-row-repair-window/Green51HereditaryShearCorrection.lean)

If \(S\) survives and all corrections are attainable, its \(2^{|S|}\) binary subset sums lie in two fibres of the observed trace map. Before requiring the leading coefficients to be nonzero, the expected size of their union is at most \(1+2q^2 2^{-n}\). The corresponding comparison for unit leading coefficients costs \(n/q\). Writing \(\mu=qh2^{-n}\), at every integer \(k<\mu\) the probability of attaining all subsets is at most
\[
\frac{\mu}{(\mu-k)^2}+\frac nq+\frac{1+2q^2 2^{-n}}{2^k}.
\]
Two rows earlier the surviving load is \(4\mu\). Taking \(k=\lfloor(8/5)\log(1/\epsilon)\rfloor\) gives a vanishing upper bound there, while the circuit bound gives a vanishing failure probability at \(n\). [Finite capacity estimate](two-row-repair-window/Green51FiniteAdaptiveCapacity.lean) · [Correction at the later prefix](two-row-repair-window/Green51TunedRepairSuccess.lean)

Kopyttsev and Mikhailov treat the number of vectors from a specified set mapped into a specified set by a random finite-field matrix. Here the fibres bound the capacity of a graph chosen after the sample. [Kopyttsev and Mikhailov](https://doi.org/10.4213/dm1091)

Exact calculations over the fields of sizes 4 and 8 checked eight finite stopping distributions, representing 41,139,024 labelled prefixes. Direct graph masks at 11,520 terminal states agreed with the rank criterion for each prescribed leading coefficient. Separate finite trace tests checked 14 mean identities and 18,463 pairs of fibres. The unrestricted Green 51 problem remains open.

Independent qualification checked 783 notebook source hashes and 786 kernel objects. There were 765 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 50 new declarations and 2740 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51AdaptiveRepairConcentration
~~~
