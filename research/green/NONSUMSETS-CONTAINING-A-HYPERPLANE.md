# Nonsumsets containing a hyperplane

Let \(S\subseteq\mathbb F_2^{m+1}\) contain a linear hyperplane \(H\) of size \(h=2^m\). Identify the other coset with \(\mathbb F_2^m\) and write \(B\) for the part of \(S\) in that coset. Then \(S=A+A\) for some \(A\) precisely when \(B\) is empty or \(B+B=\mathbb F_2^m\). If both rows of a root are nonempty, translating either row by one point of the other embeds its internal sums in \(B+B\). Conversely one point in \(H\) and the row \(B\) give a root when \(B+B\) is full. The empty row gives \(S=H\). [Recognition](hyperplane-counts/Green51HyperplaneSlabs.lean)

Let \(E_H\) be the number of such sets containing \(H\) that have no root. For \(m\ge3\),
\[
 E_H=(h-1)3^{h/2}-\binom{h-1}{2}7^{h/4}-1+r_h,
 \qquad 0\le r_h\le\binom{h-1}{3}35^{h/8}.
\]
In particular \(r_h=o(7^{h/4})\). For all hyperplanes together the number of distinct nonsumsets containing at least one is exactly
\[
 (2h-1)E_H-\binom{2h-1}{2}.
\]
These estimates count the sets \(S\) once each. The second formula holds also for \(m<3\). [Finite bound](hyperplane-counts/Green51FixedHyperplaneCount.lean) · [Exact correction](hyperplane-counts/Green51AllHyperplaneCounts.lean) · [Asymptotic remainder](hyperplane-counts/Green51TwoTermHyperplaneCount.lean)

For a nonzero \(u\), requiring \(u\notin B+B\) gives three choices on each edge of a perfect matching. Two distinct missing directions give seven independent sets per four-cycle. Three independent directions give 35 per three-cube. Three dependent directions give five per four-point complete graph, and \(5^2\le35\). The first three inclusion-exclusion sums then bound the remainder. The all-empty \(B\) contributes to the missing-direction event and has a root, accounting for the subtraction of one. [Local graph counts](hyperplane-counts/Green51MissingCubeCounts.lean) · [Intersection sums](hyperplane-counts/Green51MissingDirectionMoments.lean)

The union of two distinct hyperplanes is their unique common nonsumset. Adding any point outside the union makes the outer row cover the entire inner hyperplane by sums of pairs. No third hyperplane lies in that union. Direct enumeration of all subsets and all actual roots gives 3, 49 and 2,325 distinct exceptions in ambient dimensions 2, 3 and 4. The corresponding counts for one fixed hyperplane are 2, 10 and 162. [Two hyperplanes](hyperplane-counts/Green51TwoHyperplanes.lean) · [Incidence count](hyperplane-counts/Green51HyperplaneIncidences.lean)

Alon and Zamir proved that almost all sets containing a hyperplane are sumsets. Their proof of Theorem 7 uses the singleton construction, and Lemma 8 counts independent sets in the matching for one missing direction. The formulas above give two terms and an exponentially smaller remainder for their family \(\mathcal H_n\setminus\mathcal S_n\). Green's extremal question about the largest affine subspace forced inside a sumset remains open. [Alon–Zamir, *Sumsets in the Hypercube*, Theorem 7 and Lemma 8](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51TwoTermHyperplaneCount` in the pinned Formal Conjectures Lake environment.
