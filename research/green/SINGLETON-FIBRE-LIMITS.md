# Green 51. A Cantor set of singleton-fibre frequencies

Choose an output uniformly from a full linear image of a binary sumset $A+A$. The probability that it has exactly one preimage can converge to continuum many different values, even when the image dimension is maximal for $|A|$ and the largest affine flat in $A+A$ is a plane. The construction gives a closed set of such limits homeomorphic to binary Cantor space. This set has Hausdorff dimension zero. [Simultaneous theorem](Green51SingletonFrequencySpectrum.lean) · [Closed embedding](Green51FibreCantorEmbedding.lean) · [Dimension calculation](Green51FibreHausdorffDimension.lean)

For each infinite sequence of bits, the examples have $k=2^m$ input points in $\mathbb F_2^{6m-4}$ and a full $(2m-2)$-bit image. The exponents grow strictly. Green's guaranteed dimension at the density of each input is exactly two. If $N=k^2/4$ is the number of outputs and $f$ is the fraction with a singleton fibre, the limit for that bit sequence is in $[f,f+1/N]$. The fractions increase along each sequence. A zero first bit puts the limit in $[1/4,1/2]$. A one first bit puts it in $[9/16,5/8]$. [Actual graph sumsets](Green51FibreGraphCounts.lean) · [Finite error and monotonicity](Green51FibreFrequencyLimits.lean) · [Optimality of the quotient dimension](PRESCRIBED-QUOTIENT-IMAGES.md)

Start with two labels marked zero. Given $k$ labels, the next bit chooses a field size $q=k$ or $q=2k$. The slope lift replaces each old label by $q$ new labels. Before counting the extra sumset point zero, the exact fraction of singleton outputs decreases by
$$
\frac{4(q-1)}{kq^2}.
$$
Indeed, each old ordered distinct-label representation lifts once at every pair of new coordinates. On exactly $k(q-1)$ targets an old singleton acquires $q/2$ additional unordered pairs. The actual singleton fraction also accounts for the diagonal, which removes precisely one singleton output at each finite stage. Field-slope blocks are part of the binary concatenating construction QM. [Arbitrary tests on the pair counts](Green51FibreTestLift.lean) · [Previous finite lift and attribution](CONTROLLED-QUOTIENT-FIBRES.md) · [Davydov, Marcugini, Pambianco and Wu, §3](https://arxiv.org/html/2609.16078v1#S3)

Suppose two paths first disagree after a prefix with $k$ labels. The limit associated to the one bit exceeds the limit associated to the zero bit by at least $(2k^2-3k-1)/k^4$. This proves that a single real frequency distinguishes the entire path. Exponents at least double at each step. For every positive integer $d$, prefixes of length $j+d$ therefore cover the set of limits by $2^{j+d}$ intervals of length $4^{-jd}$. Their total $1/d$-dimensional cost is $2^{d-j}$, which tends to zero. The theorem concerns an explicit subset of attainable frequencies. The general Green 51 density function remains open. [First differing bit](Green51FibrePathSeparation.lean) · [Finite interval covers](Green51FibreIntervalCovers.lean) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Exact rational enumeration checked that all prefix intervals through depth nine were nested and ordered, with every sibling gap equal to the finite formula. For the two-zero prefix, $m=4$ and 19 of the 64 outputs have just one preimage. This count also follows directly in Lean from the lifted graph and the finite recurrence.

From the pinned Formal Conjectures checkout, run

```sh
lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51SingletonFrequencySpectrum
```
