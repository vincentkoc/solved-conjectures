# Green 51. Large linear images of doubles with two-dimensional flats

For every $n\ge10$, put $m=\lfloor(n+2)/4\rfloor$. There is a set $A\subseteq\mathbb F_2^n$ of size $2^m$ for which the largest affine flat in $D=A+A$ has dimension **two**, and a linear image of $D$ covers a whole cube of dimension
\[
d_n=\max\{0,\,2m-3-\lfloor\log_2 n\rfloor\}.
\]
The ratio $d_n/n$ tends to $1/2$. The double has exactly $1+\binom{2^m}{2}$ points, so a full linear image of this particular double has at most $2m-2$ bits. For example, at $n=256$ the proof gives 117 bits and the cardinality bound is 126. [Sparse example](Green51LargeQuotientDouble.lean) · [Dimension estimates](Green51QuotientBits.lean)

The same family attains Green's guaranteed maximum coset dimension at its own density. For $n\ge200$, in **every** linear coordinate system its double shatters a set of more than $n/10$ coordinates. At least $2^{\lfloor n/10\rfloor-2}$ more coordinate sets are shattered than there are points in the double. This separates the projection question from the affine containment question even after the coordinate system is chosen for the example. The general Green 51 density function remains open. [Simultaneous conclusion](Green51QuotientSeparation.lean) · [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

The construction starts with the notebook's sparse BCH example. Its distinct unordered pairs have different sums. A collision would persist after adjoining a fifth label to both pairs, contradicting the triple-packing bound. For a finite binary family $D$, Theorem 6 of Alon, Dietzfelbinger, Miltersen, Petrank and Tardos gives a surjective $d$-bit image when $|D|>(\ln 2)d2^d$. We formalize their proof using Lemma 2.1. At each one-dimensional extension of the kernel, a translate of the uncovered set meets it in at most the square of its previous density. One uncovered coset then gives the stopping criterion. The paper also proves a probabilistic covering theorem. [Linear Hash Functions, §2](https://web.math.princeton.edu/~nalon/PDFS/linhash13.pdf) · [Greedy proof](Green51GreedyQuotient.lean) · [Pair count](Green51SparsePairCount.lean) · [BCH example](Green51BCHPlateau.lean)

For the assertion in every coordinate system, the Sauer–Shelah inequality and the binomial expansion of $9^n$ give $|D|\,8^{n-v}\le9^n$ at VC dimension $v$. Comparing the exact size of the double with this bound forces $10v>n$. The shattered-cube deficit bound then applies to a largest shattered set. [Weighted bound and change of coordinates](Green51CoordinateExcess.lean) · [Deficit theorem](Green51ShatteredFlatDeficit.lean)

An independent enumeration tested all 65,814 binary families through dimension four, including 201,587 feasible full-image criteria and 2,688 eligible three-space-free pair counts. Direct enumeration of the BCH examples at $n=10,14$ gave doubles of sizes 29 and 121. Checking pairs of parallel planes gave maximum affine dimension two in both. Binary linear maps attained the respective cardinality limits of four and six output bits.

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51QuotientSeparation` from the pinned Formal Conjectures checkout.
