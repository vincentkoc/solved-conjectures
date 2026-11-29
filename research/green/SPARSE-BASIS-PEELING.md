# Pattern counts for bases with bounded row width

Fix \(K\) invertible binary \(n\times n\) matrices \(b_i\), one centre \(c_i\) per matrix, and an \(s\)-point pattern \(p\). Each output bit of each matrix reads at most \(B\) input bits. Write \(G\) for the number of translations \(x\) for which every \(x+p_u\) avoids a fixed erasure set of size \(t\) and satisfies \(d_H(b_i(x+p_u),c_i)>R\) for all \(i\).

* There are constants \(A,C\), depending only on \(B,K,s\), such that \(G+st\ge 2^n\exp[-C(1+\log(n+1))^2]\) whenever \(2R+A<n\).
* For every positive integer \(U\) there are constants \(A_U,F_U>0\), depending only on \(B,K,s,U\), such that \(G+st\ge 2^n/F_U\) whenever \(2R+A_U+2\lfloor(\lfloor\sqrt n\rfloor+1)/U\rfloor<n\). In particular any fixed radius \(R\le n/2-c\sqrt n\), \(c>0\), eventually gives a positive fraction before erasures.
* At constant radius loss, the surviving complement has full sumset as soon as the two-point translation bound exceeds \(2t\). The pattern can be chosen separately for every difference. [Both radius ranges](sparse-basis-peeling/Green53SparseBasisRegimes.lean) · [Finite full-sumset bound](sparse-basis-peeling/Green53FixedSparseWindows.lean)

An input bit may occur in arbitrarily many rows. The results hold for every pattern, including repeated points, and every choice of centres. The earlier polynomial count under bounded input incidence remains stronger at constant radius loss when it applies. [Bounded-incidence counts](SPARSE-BASIS-PATTERNS.md)

## Constant radius loss

For a subset \(U\) of input bits, at most \(|U|\) rows of any one invertible matrix have support contained in \(U\). The outputs on those rows have every possible value and depend only on the inputs in \(U\). Of the remaining input bits, at least half meet at most \(D=2BK\) internal rows each. Greedy colouring selects at least a \(1/[2(DB+1)]\) fraction of the bits with no two in a common internal row. Assign the rows that meet the selected set to their unique selected bit and repeat. This orients the rows in \(L=O_{B,K}(1+\log(n+1))\) layers, with at most \(D\) rows assigned to each bit. [Restriction rank](sparse-basis-peeling/Green53SparseRowRanks.lean) · [Orientation](sparse-basis-peeling/Green53ThinBasisPeeling.lean)

Put \(m=Ks\) and \(H=D(2Dm)\). On each layer a known fraction of bit assignments gives an integral vector of \(m\) signed readings in \([-H,H]^m\). Reversing all signs negates this vector and preserves earlier readings. Maintain the sum of a subset of the vectors in this finite box. On seeing \(v\), take \(+v\) and insert it if it is absent. If it is present, take \(-v\) and remove it. At least half of the bounded assignments therefore lead to a valid next state. Every final coordinate has absolute value at most \(H(2H+1)^m\), independently of the number of layers. Multiplying the per-layer counts costs at most \(\exp(C(1+\log(n+1))^2)\). [Sign choices](sparse-basis-peeling/Green53FiniteScoreStates.lean) · [Counting valid assignments](sparse-basis-peeling/Green53FairLayerCounts.lean)

## Square-root radius loss

Freeze every input bit occurring in more than \(D'\) rows. There are at most \(BKn/(D'+1)\) such bits. In each reading, the sum of the row signs supported entirely on the frozen bits has mean square at most their number, by binary character orthogonality and the restriction rank bound. Choosing \(D'\) in terms of \(B,K,s,U\) keeps these sums within the required square-root allowance on at least half the cube. Every remaining row contains an unfrozen bit of degree at most \(D'\). Orient those rows in a bounded number of layers and resample only the unfrozen coordinates. The frozen sums keep their original values throughout. [Frozen-row energy](sparse-basis-peeling/Green53HeavyRowEnergy.lean) · [Conditional counts](sparse-basis-peeling/Green53ConditionalBallBalance.lean) · [Uniform constants](sparse-basis-peeling/Green53HeavyBasisWindows.lean)

Green asks about arbitrary finite colourings of the binary cube. These bounds concern coverings by basis balls with bounded row width. Jaber and Kumar treat two arbitrary bases. [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Jaber and Kumar](https://arxiv.org/abs/2606.07918)

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in `NOTEBOOK`.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53SparseBasisRegimes
```
