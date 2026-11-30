# Comparable triples on real quadrics

An unordered pairwise 2-comparable set in a rectangular grid with coordinate sets $X,Y,Z\subset\mathbb R$ has at most $2(|X|+|Y|+|Z|)$ points on the zero set of any nonzero polynomial of the form
$$F(x,y,z)=Q(x,y,z)+cxyz,\qquad \deg Q\le 2.$$
The condition on $F$ means that it is nonzero at some real point. The bound includes reducible surfaces and their singular points. In $[N]^3$ it gives $6N$, even after independently applying arbitrary strictly increasing maps to the three coordinate alphabets. For $r$ independently parametrized surfaces covering the family it gives $6rN$. The diagonal provides $N$ points on a plane for every $N$. Thus the linear exponent for a single surface is sharp. The leading constant is an upper bound.

DeepMind's Green 88 asks for some $\delta>0$ in $|S|\le N^{2-\delta}$ for **all** pairwise 2-comparable sets. For the stated surface class, the notebook proves that exact all-$N$ inequality with $\delta=1/64$. Neither the axis maps nor the surface is fixed across sets or grid sizes. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/88.lean), [pinned two-coordinate predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean)

## Projection argument

For each nonzero gradient choose an omitted axis and a sign such that the signed gradient along the two remaining axes is nonnegative, with at least one positive component. There are six choices. If two comparable points share their omitted coordinate, both remaining coordinates must change strictly in the same direction. When the points also share their colour, the sum of their endpoint gradients has nonzero dot product with their displacement.

On any plane of constant coordinate the polynomial $F$ has total degree at most two. The sum of the endpoint gradients dotted with the displacement is therefore twice the change in $F$. Two roots cannot give a nonzero dot product. This proves injectivity of the omitted-coordinate projection within each regular colour.

For a quadric, fix a point $z$ off its zero set. Every singular root $x$ satisfies $\nabla Q(z)\cdot(x-z)=-2Q(z)$ and hence belongs to a common proper plane. Its normal supplies a colour for those roots. For $c\ne0$, each singular root of $F$ belongs to the zero set of the nonzero quadric $\partial_x F$. Use its six-colour assignment on those points. A mixed pair of regular and singular roots still has the strict sign at the regular endpoint. The original six colours suffice throughout.

For the finite exponential bound, projection onto any two coordinates is injective. A full $N\times N$ projection when $N>1$ would make the third coordinate a strictly increasing self-map of $[N]$ on every row, hence the identity on each row. Two such rows violate two-coordinate injectivity. Thus $|S|<N^2$ for $N>1$. For $2\le N\le6$ check $(N^2-1)^{64}\le N^{127}$. For $N\ge7$ use $6^{64}\le7^{63}$. The cases $N=0,1$ follow from the projection bound.

## Sources and verification

Gowers and Long study both ordered increasing sequences and unordered comparable families, including growing unordered examples in §3.3. The tripod-packing literature gives the monotone-matrix interpretation of the latter. The unrestricted Green 88 declaration stays open. [Gowers–Long](https://arxiv.org/abs/1609.08688), [Aronov, Dujmović, Morin, Ooms and da Silveira](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i1p8/pdf/), [DeepMind problem record](https://github.com/google-deepmind/formal-conjectures/issues/1744), [OMA finite-exponent formulation](https://github.com/lefttosolve2/open-math-agents/pull/114628)

The finite-grid theorem is `Green88MonotoneSurfaceGrids.grid_bound`. The uniform exponent theorem is `Green88AlgebraicGridPowerSaving.restricted`. `Green88SurfaceCoverObstruction.cover_bound` and `diagonal_lower` give the union bound and linear lower example. The exact pinned comparison checks the unordered disjunction, both distinct strict-coordinate witnesses, the positive saving, every alphabet size, and the real exponent. The one added geometric hypothesis is `onSurface S`.

Lean 4.33.1 independently rebuilt and kernel-replayed all 11 new modules. The 50 named axiom reports agree with development and host comparison and use only standard axioms. The pinned upstream inventory covers 283 source files and 1,415 object components. A separate integer-grid check of 120 surfaces tested 4,314 roots, including 570 singular roots and 189 points singular for both the surface and the lower-degree certificate. All 8,901 pairs sharing a colour and its projected coordinate failed comparability. Replay log SHA-256: `7d2974bc47fbd7ce866f8c1208812002f5098416bf402ce9c9a261c497ff255e`.

From the pinned Formal Conjectures Lake environment run the notebook replay script on `Green88SurfaceCoverObstruction`.
