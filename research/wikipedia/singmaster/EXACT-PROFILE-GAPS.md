# Longest intervals with the triangular multiplicity pattern

Write $N(t)$ for the cardinality of the pinned set of pairs $(n,k)$ with $1\le k<n$ and $\binom nk=t$. For $t>6$, its first two diagonals and their reflections contribute exactly
$$
 b(t)=2+2\mathbf 1_{\{\exists n:\,\binom n2=t\}}.
$$
Let $L(M)$ be the maximum number of consecutive integers in $[\binom M3,\binom{2M}3]$ at which $N(t)=b(t)$ throughout. Then
$$
 \lim_{M\to\infty}\frac{L(M)}{M^2}=2.
$$
For $M\ge6$, one has $L(M)\le2M^2$ and $(2M^2-L(M))^4\le K M^7$, where $K=256(200^4\cdot256\cdot8+81)$. In particular $L(M)=2M^2+O(M^{7/4})$. The maximum uses all intervals of integers in the displayed value range. [Extremal length](SingmasterExtremalRun.lean) · [Error bound and sharp limit](SingmasterSharpProfile.lean)

A value $t>6$ departs from the pattern exactly when it has a representation of depth at least three, meaning $\binom nk=t$ for some $3\le k\le n/2$. Every tetrahedral value $\binom n3$, $n\ge6$, is therefore a defect. Each gap between successive tetrahedral values has $\binom n2-1$ interior integers. A defect inside such a gap must come from depth at least four. [First two diagonals](SingmasterShallowProfile.lean) · [Exact defect criterion](SingmasterMultiplicityDefects.lean)

For $6\le A<B$, the number $E$ of row indices $A\le n<B$ whose open tetrahedral gap contains any defect satisfies $E^4\le200^4\cdot256\,B^3$. To see the exponent, choose $L$ with $\binom B3\le L^8$. At depths four through seven every contributing row is smaller than $4+3L^2$. At depths eight and above both row and depth are smaller than $8+4L$. These bounds give $O(L^2)$ distinct values, and disjoint gaps require distinct witnesses. At least one of the final $E+1$ gaps before row $2M$ is clean whenever $E<M$. Its length gives the matching lower bound. [Finite count](SingmasterDeepValueCount.lean) · [Exceptional gaps](SingmasterExceptionalGaps.lean) · [Last clean gap](SingmasterLongestProfile.lean)

Abbott, Erdős and Hanson proved the average and normal order of the multiplicity. Leshem and Sayag obtain an expansion to every fixed depth for the global count of values having multiplicity above two. Matomäki, Radziwiłł, Shao, Tao and Teräväinen bound the multiplicity in the interior of Pascal’s triangle. The notebook result concerns contiguous intervals on which every full multiplicity has a prescribed value. The merged OMA reduction separates the finiteness of each solution set from pointwise bounds in the interior and its complement. The uniform pointwise bound in Singmaster’s conjecture remains open. [Leshem and Sayag, including historical references](https://arxiv.org/abs/2611.34736) · [Interior theorem](https://arxiv.org/abs/2106.03335) · [Pinned original](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Singmaster.lean) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17860)

From the pinned Formal Conjectures Lake environment run `lake env python3 "$runner" SingmasterSharpProfile`, with `runner` pointing to the [notebook replay script](../../../scripts/replay-research). Independent replay rebuilt the pinned source and eight notebook modules on Lean 4.33.1. All nine objects passed kernel replay. The 14 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
