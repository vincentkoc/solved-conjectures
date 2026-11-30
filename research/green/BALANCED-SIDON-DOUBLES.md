# Dense doubles of balanced Sidon subsets

For every \(n\ge16\), one can choose exactly \(2^{\lceil n/2\rceil}\) labels \(A\) in the binary cube such that \(D=A+A\) has density at least \(1/16\). Write \(L=\lfloor\log_2 n\rfloor\) and \(J=\lfloor\log_2(L+1)\rfloor\). The same \(D\) satisfies
\[
 L-4\ \le\ \max\{\dim H:x+H\subseteq D\}\ \le\ 2L+2J+15.
\]
There is a linear map from the original cube onto \(n-L-5\) bits that hits every output already on \(D\). Thus prescribing positive density for the double forces exactly logarithmic order in this example. Without the output-density condition the construction also gives \(d(n,2^{-n/2})\le(2+\varepsilon)\log_2 n\) for each fixed \(\varepsilon>0\) and all sufficiently large \(n\). The optimal unconditional bound at square-root cardinality remains open here. [Square-root cardinality](SQUARE-ROOT-SIZE-SUMSETS.md) · [Green's problem 51](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.51)

The finite partition theorem works for every Sidon seed \(S\subseteq\mathbb F_2^n\), where each nonzero sum determines its unordered pair. Split \(S\) into two parts of sizes \(\lfloor|S|/2\rfloor\) and \(\lceil|S|/2\rceil\). There is a choice for which neither double contains a flat of dimension greater than \(2(L+J+6)\). For a fixed target of size \(2^k\) covered by such a double, every endpoint of its nonzero representing pairs must occur in that part. Covering the target therefore requires at least \(\sqrt{2^k-1}\) specific labels. Counting the balanced selections that contain all these labels, or contain none, and summing over affine targets proves the two-color assertion. [Forced labels](balanced-sidon-doubles/Green51SidonForcedLabels.lean) · [Balanced selections](balanced-sidon-doubles/Green51BalancedSidonPartitions.lean)

Apply the partition to the classical Sidon graph \(x\mapsto(x,x^3)\) over a binary field. Both halves have \(\binom{|A|}{2}\) distinct nonzero pair sums. Taking products with full cubes of dimension two or three gives the exact input size in every ambient dimension and preserves the density of the double. Carlet and Picek discuss the Sidon property of graphs of almost perfect nonlinear functions. The surjective linear image uses the notebook formalization of Theorem 6 of Alon, Dietzfelbinger, Miltersen, Petrank and Tardos. [Carlet–Picek](https://doi.org/10.3934/amc.2021064) · [Linear Hash Functions](https://web.math.princeton.edu/~nalon/PDFS/linhash13.pdf) · [Earlier full-image comparison](LARGE-QUOTIENT-SEPARATION.md)

The lower bound \(L-4\) applies to every binary set of density at least \(1/16\). In general \(|D|2^b\ge2^n\) and \((b+1)2^r+r\le n\) suffice to force an affine \(r\)-flat. The proof counts translations that keep a new direction outside the current subspace. Cohen and Shinkar give a stronger classical counting bound for dense sets by Gowers norms. [Cohen–Shinkar, §3](https://eccc.weizmann.ac.il/report/2014/099/download/) · [Finite dimension bound](balanced-sidon-doubles/Green51PositiveDensityFlats.lean)

An independent finite check examined every balanced subset of the cubic seeds over fields of sizes four and eight and 64 sampled balanced subsets over the field of size sixteen. It counted the actual points and affine flats in both doubles. In the sixteen-element field the doubles had 29 points and the largest dimension across the two parts ranged from two to four over the sample. The numerical budget inequalities were also checked in 2,312 dimensions.

Independent qualification checked 258 notebook source hashes and 261 kernel objects. There were 241 prior dependency-closed receipts and 20 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 44 new declarations and 893 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51DenseDoubleDimension
~~~
