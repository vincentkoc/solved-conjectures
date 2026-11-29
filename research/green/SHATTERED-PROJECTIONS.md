# Shattered projections and affine flats in binary doubles

For a binary family $D$, write $\operatorname{Sh}(D)$ for the coordinate sets on which $D$ realizes every zero-one pattern. Its VC dimension is the largest size of such a set. Every affine flat of dimension $s$ in $D$ supplies a surjective projection on $s$ coordinates. A converse holds when $|\operatorname{Sh}(D)|=|D|$, the classical shattering-extremal condition. In this case the largest actual affine dimension is exactly the VC dimension. [Information sets and the dimension identity](Green51AffineProjectionRank.lean) · [Bollobás and Radcliffe, 1995](https://doi.org/10.1016/0097-3165(95)90060-8)

## The cost of a missing flat

Suppose $U$ is shattered and no coordinate cube in directions $T\subseteq U$ lies in $D$. Then

$$|\operatorname{Sh}(D)|-|D|\ \ge\ 2^{|U|-|T|}.$$

Compress $D$ in the directions of $T$. The compression preserves its cardinality. No compressed member contains $T$, since such a member would certify a full original $T$-cube. Every direction set between $T$ and $U$ therefore disappears from the shatterer. These $2^{|U|-|T|}$ losses give the bound by the Sauer inequality. Equality is possible for every nonempty $T\subseteq U$ with one spare coordinate. Take every subset of $U$ and mark it in the spare coordinate precisely when it contains $T$. [Compression and the bound](Green51ShatteredCubeDefect.lean) · [Equality examples](Green51ShatteredCubeExamples.lean)

In particular, if $D$ shatters $v$ coordinates while its largest affine flat has dimension $s<v$, its shattering excess is at least $2^{v-s-1}$. For doubles, let $K(n,t)$ denote Kleitman’s maximum size of a binary family of diameter at most $t$. If $|A|>K(n,s+g)$ and every affine flat in $A+A$ has dimension at most $s$, then

$$|\operatorname{Sh}(A+A)|\ \ge\ |A+A|+2^g.$$

There is no closure assumption on $A$ or $A+A$. The exponent comes from the sharp sumset VC bound of Cambie, Girão and Kang, Theorem 1.2, which they derive from Katona’s union theorem. The Lean proof uses their coordinate-compression argument and the previously formalized diameter bound. [Flat and double inequalities](Green51ShatteredFlatDeficit.lean) · [Compression of symmetric differences](Green51SymmetricDifferenceCompression.lean) · [Compressed distances](Green51CompressedDistances.lean) · [VC bound](Green51ShatteredProjections.lean) · [Cambie, Girão and Kang](https://arxiv.org/abs/1808.02352)

## Exact density thresholds

At density at least $\alpha$, a double of VC dimension at most $s$ exists exactly when $\alpha\le K(n,s)/2^n$. The same criterion describes the existence of a **shattering-extremal double whose largest affine flat has dimension at most $s$**. Hamming balls and their one-coordinate cylinders attain the threshold. The unrestricted Green 51 function asks for the actual affine dimension over all doubles. [Projection criterion](Green51ShatteringCriticalWindow.lean) · [Extremal doubles](Green51ShatteringExtremality.lean) · [Finite formula for $K$](DOWNWARD-DOUBLE-CAPACITY.md) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Consequently the least eventual codimension for shattering-extremal doubles above $1/2-c/\sqrt n$, for fixed $c>0$, is $\lfloor c\sqrt{2\pi}\rfloor+1$. At the density itself the attained minima agree with the downward closed case. In particular at $c=1/\sqrt{2\pi}$ they are $n-2$ in even rank and $n-1$ in odd rank for every $n\ge2$. [Transfer of attained minima](Green51ShatteringCriticalWindow.lean) · [Critical endpoint calculation](SHARP-DOWNWARD-CODIMENSIONS.md)

For a four-coordinate example, encode vectors by bit masks and take $A=\{0,1,3,4,8\}$. Its double has eleven elements, shatters eleven coordinate sets, and contains an affine plane. No translation of the double is downward closed in these coordinates. An exhaustive check of the 65,814 possible families through four coordinates also compared the dimensions against explicit affine flats and tested the direction-wise defect bound.

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51ShatteringCriticalWindow Green51ShatteredCubeExamples` from the pinned Formal Conjectures checkout.
