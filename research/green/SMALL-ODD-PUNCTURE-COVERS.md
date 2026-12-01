# Three sumsets in odd binary dimensions

Let $V=(\mathbb F_2)^m$, and let $S$ consist of the origin of $V\times V$ together with all $(h,v)$ for $h\ne0$. For $m=3,5,7$, exactly three sumsets of the form $B_i+B_i$ are needed to represent $S$. The lower bound allows arbitrary sets $B_i$. The upper bound uses graphs of three explicit functions $V\to V$. Combined with the even-dimensional construction, the minimum is now determined for every $2\le m\le8$ and for every even $m\ge2$. [Exact minimum](small-odd-puncture-covers/Green51SmallOddCoverMinimum.lean) · [Two-sumset obstruction](PUNCTURED-SUBSPACE-UNIONS.md)

The tables come from the Gold cubic $x^3$ and two functions of the form $x^3+\sum_i b_i x^{2^i}$. Field elements are encoded as low-order-first binary coefficients. The table below gives the defining irreducible polynomials and the coefficients $b_0,b_1,\ldots$ of the two additions. The plain cubic is the third function in each dimension.

| Dimension | Field polynomial | First addition | Second addition |
| --- | --- | --- | --- |
| $3$ | $z^3+z+1$ | $5,1,6$ | $0,5,2$ |
| $5$ | $z^5+z^2+1$ | $9,27,9,26$ | $0,10,21,18$ |
| $7$ | $z^7+z+1$ | $32,105,55,76,88,54,94$ | $0,102,75,16,6,97,65$ |

For each nonzero $h$, the cubic derivative $x^3+(x+h)^3$ has image an affine hyperplane. Adding a binary linear map $L$ shifts that hyperplane by $L(h)$. To search for the two maps, we tested whether at least one of $\operatorname{Tr}(L_i(h)/h^3)$ is nonzero for every $h\ne0$. After choosing the first map, the remaining tests form a binary linear system for the second. [Bending and Fon-Der-Flaass on cubic derivatives](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r34)

The Lean certificates check the resulting tables directly in binary coordinates. For each $h\ne0$, they take the union of all three derivative images using a bit mask and prove that it contains every output. The generic comparison carries each XOR witness into the sum of two points of the same graph. Across the three dimensions this covers 17,304 nonvertical targets. The general question in odd dimensions $m\ge9$ remains open here. [Mask checker](small-odd-puncture-covers/Green51ThreeGraphMaskCertificate.lean) · [Dimension three](small-odd-puncture-covers/Green51ThreeGraphsEight.lean) · [Dimension five](small-odd-puncture-covers/Green51ThreeGraphsThirtyTwo.lean) · [Dimension seven](small-odd-puncture-covers/Green51ThreeGraphsOneTwentyEight.lean) · [Alon's original example, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf)

Independent qualification checked 73 notebook source hashes and 76 kernel objects. There were 0 prior dependency-closed receipts and 76 fresh checks, including both pinned host modules and the literal comparison. The 5 new modules matched independently compiled objects byte for byte. All 7 new declarations and 335 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SmallOddCoverMinimum
~~~
