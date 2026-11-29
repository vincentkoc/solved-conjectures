# Green 33 · progression coverage by a few translates

Let $S$ be a subset of a finite abelian group, $k=|S|$, and $\Delta$ the largest ordered multiplicity of a nonzero difference of $S$ (zero for the trivial group). Fix a direction $d$, an anchor budget $m$, and a positive integer $b$. Consider every progression $I=z+[0,L)d$ for which some $X\subseteq S$, $|X|\le m$, satisfies
$$
 c=|I\cap(X+S)|>|X|,\qquad L\le bc .
$$
Write $H(d,m,b)$ for the union of the **entire** qualifying progressions. The anchors can change from one progression to the next. The length $L$ counts requested coordinates. The count $c$ counts distinct group elements. The sum representations may repeat, the cells may overlap, and $d$ may have any order. Then
$$
 |H(d,m,b)|\le 18(bm)^2 k\Delta .
$$
In particular the estimate charges sites that none of the chosen translates cover, as well as sites they cover. The strict inequality on $c$ matters. If a single hit from one anchor sufficed, each singleton from $S+S$ would qualify at $m=b=1$. [Finite definitions and bound](Green33DenseTranslateCells.lean)

## Consequence for cyclic bases

Let $N\to\infty$, $S\subseteq\mathbb Z/N$, $k/\sqrt N\to\sqrt2$ and $|S+S|/N\to1$. For a finite collection $F$ of triples $(d,m,b)$ put $w(F)=\sum_F(bm)^2$. For every $\varepsilon>0$, eventually **every** such collection satisfies
$$
 \frac{|\bigcup_{(d,m,b)\in F} H(d,m,b)|}{N}\le\varepsilon\,w(F).
$$
In particular, boundedly many directions, boundedly many anchors per cell and fixed positive within-cell density account for a vanishing fraction of the group. This holds with no common interval length. The earlier translation-overlap theorem gives $\Delta/\sqrt N\to0$, so the finite bound supplies one coefficient for all menus. Ordinary full bases in the pinned frequent statement can meet this constraint on the same witnesses for the same absolute tolerance. Existence at $\sqrt2$ remains open. [Uniform theorem and literal source comparison](Green33DenseTranslateLimit.lean) · [Translation overlap](TRANSLATE-OVERLAP.md) · [Pinned Green 33 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## Proof of the finite estimate

Some $x\in X$ accounts for $t\ge2$ distinct labels of $S$ in $J=I-x$ and $L\le bm\,t$. Set $B=bm$. Mark every label that starts a nonzero difference $jd$ in $S$ for $0\le j<3B$. There are at most $3B\Delta$ marks. Choose one coordinate for each of the $t$ distinct labels. Divide the coordinates into consecutive blocks of length $3B$. Since $t\ge2$, the $L$ positions occupy at most $\lfloor t/2\rfloor$ blocks. Two unmarked labels cannot share a block because the earlier one would start a nonzero difference to the later one. At least half the labels are therefore marked. [Short differences and distinct coordinates](Green33DenseArcMarks.lean)

Select a longest remaining progression and remove every one intersecting it. Each removed progression lies in an enlargement of the chosen one having at most three times its length, also in a finite cyclic orbit with wraparound. The selected progressions are disjoint. Each of them has length at most $2B$ times its number of marks. Summing shows that the entire union of eligible $J$ has size at most $18B^2\Delta$. Translating by the $k$ possible anchors proves the claim. This is the finite one-dimensional covering argument underlying the non-centered maximal inequality. Bober, Carneiro, Hughes and Pierce discuss the discrete non-centered operator on the integers. [Finite group covering lemma](Green33DenseArcCover.lean) · [Bober et al., §1](https://arxiv.org/abs/1005.3030)

## Sharpness of the reciprocal-density exponent

For every $n\ge1$ take $B=2n$, $R=4B+1$ and $C_i=R(i+Ri^2)$ for $1\le i\le B$. Use the two labels $C_i,C_i+i$ in the cyclic group of order $2(C_B+2B+1)$. Reading the low digits of an unordered pair sum gives its offset, $i+j$ and $i^2+j^2$. The latter two determine the unordered pair of block indices. The possible offsets then determine the two labels. Thus every nonzero ordered difference occurs at most once. [Integer decoding](Green33DenseSidonDigits.lean) · [Cyclic Sidon proof](Green33DenseSidonBlocks.lean)

For each $1\le i\le n<j\le2n$, start an interval of length $4n$ at $C_i+C_j$. The single anchor $C_i$ produces the starting point and the site $j$ positions later. The $n^2$ intervals are disjoint by the same digit calculation. Consequently
$$
 |S|\le4n,\qquad \Delta\le1,\qquad |H(1,1,2n)|\ge4n^3.
$$
This rules out a uniform $o(b^2)\,k\Delta$ bound even with one anchor in cyclic groups. Sharpness here concerns arbitrary finite sets. These Sidon examples have sparse sumsets in their ambient groups. [Checked family](Green33DenseSidonSharp.lean)

## Verification

Lean 4.33.1 replayed 16 notebook modules in a fresh kernel check. All 27 public declarations in the seven new files reported only standard axioms. The upstream Green 33 statement type-checks directly against the predicate used in the equivalence. [Exact comparison](Green33DenseTranslateLimit.lean)

Exhaustive enumeration tested all 49,152 choices of a subset, a direction, an anchor budget in $\{1,2\}$ and a reciprocal density in $\{1,2,3\}$ at orders 2 through 9. There were 38,474 nonempty output unions. A separate calculation verified the Sidon differences and disjoint intervals for $1\le n\le44$. The Lean proof treats every $n\ge1$. [Notebook replay](../README.md#replay)

The DeepMind issue and statement PR, the Left to Solve index and Open Math Agents searches were checked for this progression criterion. The notebook's earlier one-window theorem treats direct rectangles with constrained missing sites. Here a bounded set of anchors need only cover a positive fraction. This is a personal research contribution. Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22) · [One-window result](INTERVAL-DEFECT-WINDOW.md)
