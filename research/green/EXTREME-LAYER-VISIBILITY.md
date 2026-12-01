# Mutually visible sets and convex depth

Let \(P\) be a finite planar point set. Remove the extreme vertices of its convex hull, repeat with the surviving set, and let \(h\) be the number of rounds needed to empty it. Let \(w\) be the largest number of points mutually visible **in the original set**. For nonempty \(P\),
\[
 |P|\le 1+(w-1)(w+1)^{h-1}.
\]
In particular, \(|P|\le w^2\) if at most two rounds are needed. Equivalently, at depth at most \(j+1\), more than \(1+(\ell-2)\ell^j\) points force \(\ell\) mutually visible points for every \(\ell\ge2\). These bounds impose no limit on the number of collinear points. They do require control of the number of layers. Green's conjecture allows arbitrary depth. [Finite bound](Green70RefinedDepthBound.lean) · [Pinned visibility transfer](Green70DepthVisibilityTransfer.lean.in) · [Original declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/70.lean)

### Extending an inner clique

Write \(Q\) for a surviving set, \(E\) for its extreme vertices, and \(B=Q\setminus E\), with \(b=|B|\). Every point of \(P\) lying in the convex hull of \(Q\) belongs to \(Q\). This property survives the next removal. Thus only points of \(B\) can block chords between vertices of \(E\). We remove strict extreme vertices, so nonvertex points on hull edges can survive a round.

At a fixed point of \(Q\), a blocker can hide at most one extreme endpoint. This follows from the ordering of points on a ray. Sarkar's local blocker-colouring lemma applies this matching argument to general-position patches and gives a visible subset of size at least the patch size divided by one plus its blocker count. The proof here uses a maximal visible subset to obtain the bound. [Sarkar, §3 and §10](https://arxiv.org/html/2605.00918v1#S3) · [Ray comparison](Green70ExtremeBlockerMatching.lean) · [Patch bound](Green70VisiblePatchCover.lean) · [Ambient closure](Green70ExtremeLayerGeometry.lean)

If \(T\subseteq B\) is already mutually visible, each of its vertices can lose at most \(b-1\) extreme endpoints. From the extreme endpoints compatible with every vertex of \(T\), choose a visible subset \(S\) whose closed nonvisibility neighbourhoods cover the rest. Then \(S\cup T\) is mutually visible in \(P\) and
\[
 |E|\le |T|(b-1)+|S|(b+1).
\]
For the empty core, the first summand is zero. Writing \(w_Q\) for the largest visible subset of \(Q\) in \(P\), disjointness gives \(|E|+2|T|\le w_Q(b+1)\). Iterating with a largest visible inner subset yields the stated bound. A separate product estimate gives \(|P|+1\le\prod_i(1+w_i)\), where \(w_i\) is the largest ambient-visible subset of the individual layer. [Prescribed clique extension](Green70PrescribedCliqueExtension.lean) · [Layer product](Green70LayerSizeProfile.lean) · [Termination](Green70PeelingDepth.lean)

The OMA five-point proof uses weak boundary layers and an empty-pentagon argument. Bonnet's unrestricted-depth result gives six mutually visible points for sufficiently large sets with no four collinear. The later almost-seven-clique theorem treats larger graphs under the same collinearity assumption. Here the range of target clique sizes is unrestricted and the quantitative hypothesis is on extreme-vertex peeling depth. [OMA five-point proof](https://github.com/lefttosolve2/open-math-agents/pull/43556) · [Bonnet](https://arxiv.org/abs/2608.19468) · [Almost-seven-clique theorem](https://arxiv.org/abs/2609.25727)

### Verification

The independent replay rebuilt all eight modules in a clean root at Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` on Lean 4.33.1. All 46 named axiom reports agreed with the development audit and used only a subset of `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the literal collinearity disjunction, original open-segment visibility, cardinality witness and the refined and two-layer bounds. For the host module, copy the final `.lean.in` file to a clean module root under its `.lean` name and compile it against the pinned Green 70 and the seven notebook objects. Exhaustive integer tests checked 4,096 subsets of a four-by-three grid, 7,826 layer steps and 3,755 sets of depth at most two. Replay log SHA-256 `f6e9252371fe51ab363e5bbbb1a92f92c37574b7f334fe487d9a0ca6d33a72d6`.
