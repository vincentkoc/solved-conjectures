# Covering the complement of a punctured subspace

Write $K=\mathbb F_{2^m}$, $m\ge2$. In the additive group $K^2$, let $S$ consist of the origin and all points with nonzero first coordinate. The least number of sets $B_i$ for which $S=\bigcup_i(B_i+B_i)$ lies between three and four, inclusive. For even $m$ it is exactly three. The lower bound allows arbitrary summands, with no conditions imposed on their sizes. The construction and bounds transport to two binary vector spaces of dimension $m$. [Formal statement](punctured-subspace-unions/Green51PunctureCoverCounts.lean)

Each $B_i$ has at most one point above each first coordinate, since a pair in one fibre would give a forbidden vertical sum. Extend each partial graph to a function $f_i:K\to K$. Covering the horizontal layer $h\ne0$ requires the combined images of $x\mapsto f_i(x)+f_i(x+h)$ to contain $K$. With two graphs there are just $|K|$ unordered pairs across the two sheets for each $h$. Every target must occur exactly once. Consequently $x\mapsto f_0(x)+f_1(x+h)$ is a permutation for every $h$, including zero. A collision would give equal derivatives from distinct sheets. Placing the two functions on the slices of $K\times\mathbb F_2$ would now cover every nonzero derivative direction with a single graph, contrary to the dimension bound for vectorial bent functions. [Two-sheet collision](punctured-subspace-unions/Green51PairedSheetCollision.lean) · [Tagged graph](punctured-subspace-unions/Green51TwoSheetObstruction.lean) · [Nyberg's bound](https://doi.org/10.1007/3-540-46416-6_32)

Four graphs suffice by restricting the earlier reciprocal construction to its four horizontal slices. For even $m$, choose $b\ne0,1$ and take the three graphs of $x^3/c$ for $c\in\{1,b,1+b\}$. Along a nonzero $h$, the derivative at $x=hy$ is $h^3(y^2+y+1)/c$. The absolute trace of $1$ vanishes in even degree. Any target $v$ therefore occurs whenever $\operatorname{Tr}(cv/h^3)=0$. The three traces sum to zero in $\mathbb F_2$, so at least one vanishes. The question of three versus four in odd degree $m\ge3$ remains open here. [Four sheets](punctured-subspace-unions/Green51TaggedDerivativeSlices.lean) · [Cubic construction](punctured-subspace-unions/Green51CubicTraceCover.lean)

Alon gave this punctured-subspace example as an obstruction to one sumset. Alon and Zamir studied the number of sumsets required to express typical subsets. The present bounds apply to this explicit family. The earlier notebook theorem treats one sumset and all patterns supported on one subspace. [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf) · [Alon and Zamir](https://doi.org/10.1137/24M165569X) · [Single-sumset threshold](SUBSPACE-SUMSET-ROOTS.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Finite checks covered every nonzero horizontal direction over fields of orders $4,8,16,32,64,128,256$. The three cubic graphs covered every target in each even degree tested. At order four, all 32,896 unordered pairs of full functions covered at most ten of the twelve nonvertical targets.

Independent qualification checked 65 notebook source hashes and 68 kernel objects. There were 10 prior dependency-closed receipts and 58 fresh checks, including both pinned host modules and the literal comparison. The 6 new modules matched independently compiled objects byte for byte. All 13 new declarations and 320 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PunctureCoverCounts
~~~
