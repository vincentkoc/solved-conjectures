# Largest roots and their deletions for a periodic sumset

Let \(S\) be a sumset in a finite binary group \(Q\) and let \(M\ge2\) be the largest cardinality of a root \(B\) with \(B+B=S\). Lift the target to \(S\times H\), where \(H\) is any finite abelian group of order \(h\). Its largest root has \(Mh\) points. For every \(0\le j<h\), the exact number of labelled roots with \(Mh-j\) points is
\[
\#\{B\subseteq Q:B+B=S,\ |B|=M\}\binom{Mh}{j}.
\]
Thus each such root is obtained uniquely by choosing a maximum quotient root \(B\) and deleting \(j\) points from \(B\times H\). The result applies to every binary quotient, in particular to periodic targets in \(\mathbb F_2^n\) after choosing a complement to the period subspace. [Exact count](periodic-root-shadows/Green51LiftedRootShadows.lean) · [Maximum and examples](periodic-root-shadows/Green51PeriodicSlabSpectrum.lean)

To see why the deletion budget is \(h-1\), consider two occupied quotient fibres. After fewer than \(h\) deletions their remaining sizes sum to more than \(h\), so their mixed sums still attain every value of \(H\). One of the two fibres also retains more than half its points and realizes every vertical sum, since each quotient label doubles to zero. Conversely, projecting a root gives a root of \(S\). A set with \(Mh-j\) points must project onto \(M\) labels when \(j<h\). Its projection therefore recovers the unique maximum root above it. At \(j=h\), deleting a whole fibre from the full set in \(\mathbb F_2\times H\) destroys every odd sum. [Surviving sums](periodic-root-shadows/Green51TwoFibreRepresentations.lean) · [Unique completion](periodic-root-shadows/Green51PeriodicRootCompletion.lean)

One application gives an explicit maximum when the odd row is prescribed. In \(\mathbb F_2\times G\), require the odd row of \(A+A\) to be a fixed nonempty \(T\subseteq G\). The largest possible \(|A|\) is \(|T|+|\operatorname{Stab}(T)|\). Kneser's addition theorem bounds the sum of the two input row sizes. The rows \(T\) and \(\operatorname{Stab}(T)\) attain equality. If \(T+T=G\), they also realize the full even row. This includes every target missing fewer than \(|G|/2\) points, all in the odd row. The binomial count then gives every near-maximum multiplicity for its periodic lifts. The Kneser input is the signed notebook port of the Bakšys–Dillies formalization, adapted by Jenil Bodhani. [Maximum with prescribed odd row](periodic-root-shadows/Green51OddRowKneserBound.lean) · [Kneser input and attribution](Green39PeriodicKneserInput.lean) · [Earlier recognition criterion](hyperplane-counts/Green51HyperplaneSlabs.lean)

A separate enumeration computed all 65,812 candidate roots in binary dimensions one through four. It checked 82 predicted near-maximum counts representing 28,512 roots. The count failed at the first excluded deletion size for 23 choices of target and period. It also checked the maximum formula for 274 nonempty odd rows with even row \(T+T\).

Independent qualification checked 40 notebook source hashes and 43 kernel objects. There were 0 prior dependency-closed receipts and 43 fresh checks, including both pinned host modules and the literal comparison. The 6 new modules matched independently compiled objects byte for byte. All 23 new declarations and 202 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PeriodicSlabSpectrum
~~~
