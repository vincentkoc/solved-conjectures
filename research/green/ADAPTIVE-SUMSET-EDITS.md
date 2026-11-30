# Adaptive edits to a critical binary sumset

Let \(N=2^n\), and choose \(A\) uniformly among the \(s\)-element subsets of \(\mathbb F_2^n\). Suppose \(n,s\to\infty\) and \(s^2/(2N)\to\lambda>0\). Choose any integer edit budget \(H=o(s/n)\). For every fixed \(\varepsilon>0\), with probability tending to one, **every** \(C\subseteq\mathbb F_2^n\) with \(h=|A\mathbin{\triangle}C|\le H\) satisfies
\[
  \big|\,|C+C|-|A+A|-(|C|-s)s e^{-\lambda}\,\big|\le\varepsilon hs .
\]
The number of insertions, the number of removals and the edited labels may all be chosen after observing \(A\). In particular, each single insertion increases the sumset size by \((e^{-\lambda}+o(1))s\), and each single removal decreases it by the same amount, uniformly over the label. Replacing labels while keeping the sample size fixed changes the sumset size by \(o(hs)\). At square-root cardinality \(s=2^{\lceil n/2\rceil}\), the coefficient is \(e^{-1/2}\) in even dimensions and \(e^{-1}\) in odd dimensions. [Simultaneous edit law](adaptive-sumset-edits/Green51CriticalSumsetEditLaw.lean) · [Earlier unedited sumset law](UNIFORM-POISSON-HISTOGRAM.md)

There is a finite estimate in terms of the observed fraction \(p_A=1-|A+A|/N\) of missing sums. Suppose \(n>0\), \(1296n^5\le s\le N\), \(ns\le N\), and \(s^2\le2KN\) for an integer \(K\). Outside a fraction at most \((2(2K)^{2K}+2)/N^2\), all sets \(C\) satisfy
\[
   \big|\,|C+C|-|A+A|-(|C|-s)s p_A\,\big|
     \le 3hs/n + 2(8n+1)h^2 .
\]
There is no edit budget in this finite inequality. The restriction on \(H\) in the limit makes the right-hand side \(o(hs)\). [Finite confidence bound and edit estimate](adaptive-sumset-edits/Green51AdaptiveEditBudget.lean)

For each possible edited label \(x\), first remove \(x\) if present and count the other labels \(y\) for which \(x+y\) is missing from that smaller sumset. A uniform bound on the multiplicities of nonzero sums makes this statistic Lipschitz on the good samples. The proof extends the statistic from that family by taking the maximum of its value minus a distance penalty, then applies the slice concentration inequality to the extension. Translation gives the same centering constant for every label. Summing the raw missing counts over all \(x\) gives \(s(N-|A+A|)\) exactly. Reinserting the contributions at the \(s\) labels in the sample changes the total by at most \(s^2\). [Extension on a finite slice](adaptive-sumset-edits/Green51FiniteSliceEnvelope.lean) · [Common observed center](adaptive-sumset-edits/Green51AverageInfluence.lean) · [Warnke on typical bounded differences](https://arxiv.org/abs/1212.5796)

For a batch of \(u\) insertions, the missing sums supplied by two different new labels overlap in at most the largest nonzero representation count of the old sample. At most \(u^2\) sums can use two new labels. Applying the insertion bound twice from the common subset \(A\cap C\) handles simultaneous additions and removals. The fixed-size Poisson law for the unedited sample then gives the coefficient \(e^{-\lambda}\). Hemmady, Lott and Miller study a related critical transition for the size of sums and differences of Bernoulli samples in cyclic groups. [Batch counting](adaptive-sumset-edits/Green51BatchSumsetChanges.lean) · [Signed cardinality change](adaptive-sumset-edits/Green51EditedSumsetCardinality.lean) · [Hemmady, Lott and Miller](https://arxiv.org/abs/1608.03209)

An independent enumeration checked 29,706 single-label scores and 161,599 addition or removal batches of one or two labels on the square-root slices in dimensions one through four. In dimension four the 21,840 choices of an outside label yielded 6,720 gains of one and 15,120 gains of four. The 7,280 choices of an inside label yielded 560 losses of zero and 6,720 losses of three.

Independent qualification checked 469 notebook source hashes and 472 kernel objects. There were 303 prior dependency-closed receipts and 169 fresh checks, including both pinned host modules and the literal comparison. The 16 new modules matched independently compiled objects byte for byte. All 72 new declarations and 1731 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CriticalSumsetEditLaw
~~~
