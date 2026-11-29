# Realizing every divisor pair in one sumset

For every \(r\ge1\) and every bound \(M\), there is a squarefree \(k\) with exactly \(r\) prime factors, all exceeding \(M\), and a row \(B\subseteq\mathbb F_2^n\) of size \(k\) whose double misses exactly one element. Put \(T=(\{(0,0)\}\cup(\{1\}\times B))+(\{(0,0)\}\cup(\{1\}\times B))\). Then
\[
 \{\,|A|:A+A=T\,\}=\{\,a+k/a:a\mid k\,\},\qquad
 \#\{\,|A|:A+A=T\,\}=2^{r-1}.
\]
The row cube has order at most \(2^{r+1}k\). Every ordered factorization \(ab=k\) occurs as the two fibre sizes of a root of \(T\). Since the two fibre sizes of any such root have product \(k\), this is the full attainable set of cardinalities. [Existence](complete-divisor-spectra/Green51SeparatedPrimeStrata.lean) · [Universal divisor bound](complete-divisor-spectra/Green51DivisorReadouts.lean)

There is also a test on the factors of a prescribed \(k\). Take any \(r\) distinct primes at least 11. If \(32\cdot 2^{r+1}p^r\le q\) for each two of them with \(p<q\), their product satisfies the conclusion. The stronger recursive criterion only requires the incoming prime to exceed or equal \(32\cdot2^{j+1}\) times the product of the preceding \(j\) primes. [Spacing criterion](complete-divisor-spectra/Green51SeparatedFactorCriterion.lean) · [One-prime extension](complete-divisor-spectra/Green51CompleteDivisorRows.lean)

At a prime row size the only factorization up to order is \(1\cdot p\). When a fresh prime is adjoined, it divides one of the two factors in every proposed new split. The existing split of the old row can place the fresh graph on that side. The resulting row is common to all the choices. With the fresh prime larger than the old row size, the smaller factors identify the old divisors uniquely, and the two complementary divisors give the same total. [Prime divisor pairs](complete-divisor-spectra/Green51PrimeDivisorPairs.lean) · [Partial graph lifts](TYPICAL-ROOT-MULTIPLICITY.md)

For \(k=11\cdot1031=11,341\), a 65,536-point row cube gives a sumset with root cardinalities exactly 1,042 and 11,342. Direct binary convolution checks two explicit roots. If two factors are too close, the earlier separation inequality can rule their sizes out. [Fibre ratio obstruction](RECIPROCAL-DERIVATIVES.md)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SeparatedFactorCriterion` in the pinned Formal Conjectures Lake environment.
