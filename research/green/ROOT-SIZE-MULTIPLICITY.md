# Distinct root cardinalities for one binary sumset

For each \(n\ge8\) there is a set \(B\subseteq\mathbb F_2^n\) of size \(2^{n-1}\) such that \(B+B\) misses just one element and one sumset in \(\mathbb F_2^{n+1}\) has at least \((n+3)/10\) distinct root cardinalities. The sumset is \(T=(\{(0,0)\}\cup(\{1\}\times B))+(\{(0,0)\}\cup(\{1\}\times B))\). Every cardinality counts a finite \(A\) with \(A+A=T\). Its largest affine subspace has dimension \(n-1\). [Common sumset and dimension](root-size-multiplicity/Green51LinearRootMultiplicity.lean) · [Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

For every row of this size with one missing sum, \(T\) has at most \(\lfloor(n-1)/2\rfloor+1\) different root cardinalities. The two fibres of a root have sizes \(c,d\) with \(cd=2^{n-1}\), and the root has \(c+d\) points. Counting unordered factor pairs gives the bound. The maximum number of sizes therefore grows linearly with \(n\). Distinct cardinalities also distinguish translation orbits. [Counting the readouts](root-size-multiplicity/Green51RootSizeReadouts.lean) · [One-hole roots](ONE-HOLE-ROOT-ORBITS.md) · [Abboud, Fischer, Safier and Wallheimer, Lemma 3.4](https://arxiv.org/html/2410.18661v1#S3)

## Keeping the square fixed

Start with a four-point row in dimension three. Write \(C,D\) for two subsets containing zero with \(C+D=B\) and \((C+C)\cup(D+D)=B+B\). Choose a binary function \(f:W\to V\) with \(f(0)=0\) and every nonzero derivative onto. Replace each fibre \(B\) over \(w\in W\) by \(f(w)+B\). To split this new row, place the graph of \(f\) on either the \(C\) or the \(D\) side. Both choices give the same row and its same missing sum. The two choices multiply the respective fibre size by \(|W|\). This operation works for every split already present. [Common graph step](root-size-multiplicity/Green51CommonGraphStep.lean) · [Derivative construction](RECIPROCAL-DERIVATIVES.md)

When \(m=2^j\) and \(n=5m-2\), iteration supplies the fibre sizes \(2^{5i}\) and \(2^{5(m-1-i)+2}\) for \(0\le i<m\). Their exponents belong to different classes modulo five, giving \(m\) distinct sums of fibre sizes. For every integer \(\lceil(n-1)/2\rceil\le r\le n-1\), a root of this same square has size between \(2^r\) and \(5\cdot2^r\). Varying the last graph domain gives the lower bound in the other dimensions. [Dyadic size windows](root-size-multiplicity/Green51DyadicRootSizeWindows.lean) · [All dimensions](root-size-multiplicity/Green51ManyRootCardinalities.lean)

In dimension 18 the row has 131,072 elements. Direct binary convolution of each root with itself gives the same sumset at root sizes 1,152, 4,128, 32,772 and 131,073.

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51LinearRootMultiplicity` in the pinned Formal Conjectures Lake environment.
