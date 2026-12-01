# One adaptive shear before the random cubic cover window

Let \(K=\mathbb F_{2^m}\), \(q=2^m\), \(j=2^{e+m}-3\), and \(H=\{h^j:h\in K^\times\}\). Draw the coefficients of the first \(n\) graphs \(u_ix^3+b_ix^{2^e}+z_i\) independently and uniformly in \(K^\times\times K\) for \((u_i,b_i)\). The translations \(z_i\) may depend on these draws. A nonvertical displacement \((h,y)\) has label \((h^j,y/h^3)\). Points with the same label are omitted together by the graph self-sumsets.

Suppose \(m\to\infty\) and \(|H|/q\to0\). There are prefix lengths \(n\) at which both of the following hold.

* With probability tending to one, for **every** prescribed nonzero leading coefficient \(a\) and **every** subset of the surviving labels, a choice of shear \(b\) leaves precisely that subset after adding \(ax^3+bx^{2^e}+c\), for every translation \(c\). In particular the empty subset gives complete nonvertical coverage.
* After the same prefix, the probability of complete coverage using any fixed number of additional independent random graphs tends to zero.

Write \(\epsilon=|H|/q+\sqrt q/|H|\), \(\mu=q|H|2^{-n}\), and \(T=\max(1,-\log(\epsilon)/2)\). The construction gives \(T/2\le\mu\le T\), with \(\mu\to\infty\). On the explicit Galois-field sequence from the sparse power-index construction, \(n\) falls below the ordinary critical prefix by a number of rows tending to infinity. [Sparse-window theorem](adaptive-cubic-repair/Green51SparseAdaptiveRepairWindow.lean) · [Explicit fields](adaptive-cubic-repair/Green51RealizedEarlyCubicRepair.lean)

The failure probability at finite size is at most \(n/q+q2^{-n}+\epsilon e^\mu\). Repeated first coordinates among survivors share a nonzero vertical difference annihilated by every row. For distinct first coordinates, a minimal binary relation of size \(s\ge3\) leaves \(s-1\) independent coordinates after one deletion. Counting the unordered zero-sum relations in \(H\) saves a factor \(s!\); summing their survival bounds gives the exponential term. On an independent set the trace map from shears onto bit patterns is surjective, even after prescribing \(a\). [Circuit count](adaptive-cubic-repair/Green51UnorderedOrbitRelations.lean) · [Finite failure estimate](adaptive-cubic-repair/Green51PhysicalOneRowRepair.lean)

Kopyttsev and Mikhailov study counts of restricted solutions of random finite-field linear systems. The correction here is a choice of one coefficient after observing the preceding cubic graphs. [Kopyttsev and Mikhailov](https://doi.org/10.4213/dm1091)

Enumeration in fields of size 4, 8, 16 and 32 checked 139,120 physical graph fibres and 55,001 prescribed-leading-coefficient cases. In 26,269 cases with independent first coordinates every survivor pattern occurred. The 28,732 dependent controls had exactly \(2^r\) patterns at binary rank \(r\). The four-element tests also counted 1,085,760 prefixes with multiplicity. The unrestricted Green 51 problem remains open.

Independent qualification checked 766 notebook source hashes and 769 kernel objects. There were 390 prior dependency-closed receipts and 379 fresh checks, including both pinned host modules and the literal comparison. The 16 new modules matched independently compiled objects byte for byte. All 49 new declarations and 2692 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RealizedEarlyCubicRepair
~~~
