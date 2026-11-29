# A Hamming-ball obstruction to rank bounds in Green 51

A rank bound for four colours takes the form `a n + B < m g`. It promises that every set of binary directions in dimension $n$ with no odd zero sum shorter than $g$ avoids the common kernel of two linear forms. Every such bound satisfies $m\le 2a$. At equality it also requires $B\ge 3a$. The [matching-frequency bound](MATCHING-FREQUENCY-BOUND.md) attains $m/a=586/390$. Together these estimates leave the interval between $586/390$ and two for arbitrary directions. [Formal rank obstruction](Green51HammingGirthBarrier.lean)

## The finite example

Fix $d\ge1$ and $t\ge0$. Set $n=d(2t+1)+1$ and let $A$ consist of the vectors of weight at most $dt$ in $\mathbb F_2^n$. Then

- the missing directions of $A+A$ are exactly the vectors with at most $d$ zero coordinates,
- the shortest odd dependence among those directions has length $2t+3$, and
- the largest affine subspace in $A+A$ has dimension $n-d-1$.

For $d=2$ this gives $n=4t+3$ and $g=2t+3$. Any proposed rank bound must therefore satisfy $m(2t+3)\le a(4t+3)+B$ for every $t$. The construction uses the classical Hamming-ball example of Ruzsa and Green. Sanders gives the near-half density context. The slope obstruction concerns the information retained by `RankBound`; the density of the original set can carry more information. [Joint theorem](Green51HammingGirthBarrier.lean) · [Sanders, Theorem 1.3](https://arxiv.org/abs/1003.5649)

The double of a radius-$r$ ball is the radius-$2r$ ball. Split a support into two sets of size at most $r$ to get the reverse inclusion. The ball of radius $w$ contains a coordinate subspace of dimension $\min(n,w)$, and every affine space contains a point of weight at least its dimension. This proves the exact dimension and gives an explicit upper bound for the pinned `Green51.guaranteedMaxCosetDim` from the binomial count of the original ball. [Ball doubles and coset dimension](Green51HammingBallCosets.lean) · [Affine weight lemma](Green50Sharp.lean)

## The exact threshold for increasing families

Write $D_{n,d}$ for the vectors with at most $d$ zero coordinates. The zero positions of any odd zero sum must cover all $n$ coordinates. Thus a relation of length $s$ requires $ds\ge n$. Conversely, take the least odd $g$ satisfying $dg\ge n$. Assign coordinate $j$ to block $j\bmod g$ and take the complements of the blocks. These $g$ vectors are distinct, each has at most $d$ zeros, and their sum vanishes. This gives the odd girth in every rank, including the case with one empty block. [Lower bound](Green51UpperLayerDirections.lean) · [Shortest circuits](Green51UpperLayerCircuits.lean)

Call a family increasing if changing zeros to ones preserves membership. An increasing family meets every linear subspace of codimension at most $d$ exactly when it contains $D_{n,d}$. To see necessity, impose zeros at each of the at most $d$ zero positions of a test vector. Any direction in that kernel can be increased to the test vector. Conversely, the affine weight lemma shows $D_{n,d}$ meets every affine flat of codimension at most $d$. More generally, an increasing family admits an odd zero word of a specified length exactly when that many zero sets can cover the coordinates. [Kernel and cover criteria](Green51UpperLayerFlats.lean)

Consequently an increasing family that meets every such kernel and has odd girth at least $2t+3$ exists exactly when $d(2t+1)<n$. At the first possible rank, the Hamming ball above realizes this family as the complement of its double. [Sharp monotone threshold](Green51MonotoneGirthThreshold.lean)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51HammingGirthBarrier` from the pinned Formal Conjectures checkout.
