# Roots of a binary sumset after one deletion

Let \(H\) be a binary vector space of order \(h\). Suppose \(B\subseteq H\), \(|B|=k\), and \(B+B=H\setminus\{u\}\) for \(u\ne0\). In the group \(\mathbb F_2\times H\), delete \((0,u)\) from the set with rows \(H,B\). Call the result \(T\). Its canonical root \(A_0\) has rows \(\{0\},B\).

Every root \(A\) of \(T\) has rows \(C,D\) whose addition map \(C\times D\to B\) is bijective. Consequently \(|C||D|=k\) and \(|A|=|C|+|D|\). The maximum root size is exactly \(k+1\). Its roots are precisely the translates of \(A_0\), giving \(2h\) distinct maximum roots when \(k>1\). For prime \(k\) these are all the roots. [Direct factorization](root-orbits/Green51DirectRootFibres.lean) · [Maximum size](root-orbits/Green51MaximumRootSize.lean) · [Translation orbit](root-orbits/Green51MaximumRootOrbit.lean)

To see injectivity, put \(K=C+C\) and \(L=D+D\). The root equations give \(K\cup L=H\setminus\{u\}\) and \(K+L=B+B\). If a nonzero \(z\) belonged to both \(K\) and \(L\), then \(z+u\) would belong to their union. Pairing it with \(z\) in the opposite set would put \(u\) in \(K+L\). The same argument shows that every distinct pair of labels in either fibre extends to four distinct labels there with sum \(u\). Thus any root outside the maximum orbit has both fibre sizes at least four and satisfies
\[
 |A|\le \lfloor k/4\rfloor+4 .
\]
[Separation of the two squares](root-orbits/Green51PuncturedFibreSums.lean) · [Four-label completion](root-orbits/Green51ComplementaryFibrePairs.lean) · [Root-size gap](root-orbits/Green51SmallNoncanonicalRoots.lean)

The bound is attained in every ambient binary dimension \(10+n\), \(n\ge0\). Here \(k=256\cdot2^n\). The two displayed roots have sizes \(k+1\) and \(k/4+4\). Their construction uses the four vertices \(0,e_1,e_2,e_3\) in a three-dimensional fibre and a graph whose nonzero derivatives are surjective. In dimension ten the two roots have sizes 257 and 68 and their common square has 767 points. [Graph construction](root-orbits/Green51GraphAlternativeRoots.lean) · [All dimensions and exact sizes](root-orbits/Green51RankThreeGraphRoots.lean)

At fixed outside size with \(k^2/(2h)-\log h\to t\), write \(\lambda=e^{-t}\). The fraction of **all** \(k\)-subsets \(B\) which have one missing direction and yield just one translation orbit of roots tends to \(\lambda e^{-\lambda}\). Indeed, a row with another root can be recovered from a subset of the ambient space of size at most \(\lfloor k/4\rfloor+4\). For \(h\ge16,\ k\ge336,\ 2k\le h,\ 8k^3\le h^2\), such rows have fraction at most \(1/h\). All four inequalities hold eventually at every fixed critical offset. The resulting \(T\) are distinct and have largest affine flat of codimension two. [Finite counting error](root-orbits/Green51SparsePrimitiveRows.lean) · [Limiting fraction](root-orbits/Green51CriticalPrimitiveRoots.lean) · [Affine dimension and all-root property](root-orbits/Green51CriticalRootGeometry.lean)

Abboud, Fischer, Safier and Wallheimer call a root *primitive* if all other roots are its translates by elements killed by two. Their Lemma 3.4 constructs a primitive root by adjoining an independent point to an irreducible set. Here the missing direction forces direct factorization for every possible root and gives a sharp gap between attainable sizes. [Recognizing Sumsets is NP-Complete, §3](https://arxiv.org/html/2410.18661v1#S3)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CriticalRootGeometry Green51RankThreeGraphRoots` in the pinned Formal Conjectures Lake environment.
