# Induced universality in the sumset of a random binary sample

Choose \(A\) uniformly among the \(2^{\lceil n/2\rceil}\)-element subsets of \(\mathbb F_2^n\). Join distinct vertices \(x,y\) exactly when \(x+y\in A+A\). With probability tending to one, this graph contains **every graph on \(\lfloor n/6\rfloor\) vertices as an induced subgraph**. The embeddings preserve edges and nonedges. The same sample works for all the requested graphs. This covers all dimensions even though the limiting edge densities differ between the two parities. [Power-of-two sampling theorem](induced-sumset-universality/Green51PowerOfTwoUniversality.lean) · [Counts of fixed patterns](POISSON-GRAPH-PATTERNS.md)

More generally set \(N=2^n\) and suppose \(s^2/(2N)\to\lambda>0\) with \(n,s\to\infty\). Put \(u=\min(e^{-\lambda},1-e^{-\lambda})\). For every \(\theta\ge0\) satisfying
\[
  \theta\log(1/u)<\tfrac14\log 2,
\]
and all integer sizes \(m\le\theta n\), the exceptional fraction is eventually at most \(2N\exp(-cN^\xi)\) for some \(c,\xi>0\). In the balanced case \(\lambda=\log 2\), every fixed \(\theta<1/4\) works. These constants provide lower bounds on the number of vertices of an induced-universal pattern. [Rate theorem](induced-sumset-universality/Green51InducedUniversalityExponent.lean)

The finite test retains the sizes of both vertex sets in the Walsh estimate. For a signed adjacency request of probability \(q\) and target set \(V\), let \(U\) be the vertices with fewer than \(\gamma|V|\) valid neighbors. A spectral bound \(B\) gives \(|U||V|(q-\gamma)^2\le B^2\). A greedy embedding maintains a separate set of candidates for each unassigned vertex. At each step it discards the vertices failing a neighborhood request, chooses one of the remaining candidates and removes that vertex from the later sets. The finite deterministic condition, the exact exceptional probability and the embedding into a Mathlib simple graph are all stated separately. The graph argument uses the classical theory of pseudorandom graphs developed by Thomason and the spectral counting method of Alon and Chung. [Thomason, *Pseudo-Random Graphs*](https://www.sciencedirect.com/science/article/pii/S0304020808730639) · [Alon and Chung, *Explicit Construction of Linear Sized Tolerant Networks*](https://www.sciencedirect.com/science/article/pii/S0167506008707660) · [Fourier estimate for the fixed-size sample](POISSON-CAYLEY-MIXING.md)

For the rounded sample size, the even and odd parameters are \(1/2\) and \(1\). In both cases \(4/11<u\) and \(\log(11/4)/6<(\log 2)/4\), giving the common sixth. The primary declarations are `Green51InducedSumsetUniversality.all_dimensions`, `threshold_rate`, `balanced` and `finite_universal_bound`. The host audit checks the pinned binary cube, literal two-fold sumset and induced graph embedding.

An independent enumeration tested all 1,820 four-point samples in dimension four. Exactly 1,680 of their sumset graphs contain all four isomorphism types on three vertices. The other 140 contain three types. On four vertices the respective counts of realized types are eight and five out of eleven. The check also enumerated all 70 four-point samples in dimension three and 64 deterministically seeded eight-point samples in dimension five.

Independent qualification checked 488 notebook source hashes and 491 kernel objects. There were 476 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 12 new modules matched independently compiled objects byte for byte. All 44 new declarations and 1805 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PowerOfTwoUniversality
~~~
