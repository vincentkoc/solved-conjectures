# Green 33 · intervals with one window of missing sites

Let $S\subseteq\mathbb Z/N$ have $k$ labels. A pair of independently chosen subsets $X,Y\subseteq S$ certifies a translated interval $I=z+[0,L)$ if $2\le L\le N$, addition is injective on $X\times Y$, all sums lie in $I$, and both endpoints of $I$ are attained. Inside $I$, all sites outside **one** window $z+[p,p+w)$ are attained, with $p+w\le L$ and $w\le W$. The window can contain any pattern of attained and missing sites. A fresh choice of both subsets and the window is allowed at every residue. Write $H_W$ for the union of the attained sums of every such pair.

Mark $a\in S$ whenever another label differs from it by $\pm j$ for some $1\le j\le\min(W+1,N-1)$, and call this set $T_W$. Then
$$
 3(k+1)^2+16W\le 8N+4 \quad\Longrightarrow\quad H_W=T_W+S.
$$
Every explained residue therefore already has a two-site witness. Conversely, for a step of length $j$, the two endpoints and a singleton opposite factor leave a window of just $j-1$ interior sites. The formula includes arbitrary overlapping rectangles and all interval lengths, including cells that cross zero. For $W=0$ it recovers the exact interval result. [Finite classification](Green33WindowOutputEquality.lean) · [Exact progression case](OVERLAPPING-PROGRESSION-RECTANGLES.md)

## Consequences for ordinary bases

Let $M_S$ be the largest number of ordered representations of any nonzero difference of $S$. Under the finite size condition,
$$
 |H_W|\le2(W+1)M_S k,\qquad
 |S+S|\le |H_W|+\binom{|S\setminus T_W|+1}{2}\le\binom{k+1}{2}.
$$
At critical size and density-one ordinary coverage the normalized peak $M_S/\sqrt N$ tends to zero. Every fixed width eventually satisfies the size condition. In fact for every $\varepsilon>0$, eventually $|H_W|/N\le\varepsilon(W+1)$ simultaneously for **all** widths. In particular each bounded width explains a vanishing fraction. For large $W$ the trivial upper bound one ensures uniformity even beyond the finite classification range. [Density and frequent equivalence](Green33WindowDensity.lean) · [Translation overlaps](Green33TranslateOverlap.lean)

The pinned Green 33 declaration is equivalent to asking for its same frequent positive orders, ordinary coverage and absolute $\sqrt2$ tolerance, with the simultaneous width estimate on the same witnesses. This supplies a structural constraint on possible bases. Existence at $\sqrt2$ remains open. [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Checked comparison](Green33WindowDensity.lean)

## Two complete ends determine the factors

Cyclic wraparound would force a whole gap. Normalize at a representation of $z$. If $a+b\ge N$ for ordinary coordinates $a,b<L$, every site from $2L-N-1$ through $N-L$ is absent. A wrapping sum lands below that gap. For a nonwrapping sum there either $u+b$ or $a+v$ must wrap, placing one summand above the gap, or both crossed sums are below $L$, forcing $u+v$ below it. When $3L+w\le2N+1$, the gap contains two positions at distance $w$, so the prescribed window cannot hide it. The inequality follows from $L\le|X||Y|+w$ and $4|X||Y|\le(k+1)^2$. [Span, wraparound and ordinary lift](Green33WindowCyclicLift.lean)

For the integer problem let $0,U$ and $0,V$ be the attained extremes of the two normalized factors. Then $U+V=L-1$. Directness forbids both factors having a unit difference, so orient them with $Y$ having none. Below the window, the complete prefix gives every $x\in X$ with $x+1<p$ a unit neighbour in $X$. The prefix lemma uses the first digit block of de Bruijn's argument with uniqueness on all inputs and coverage only below the cutoff. The same lemma on the reflected suffix supplies a unit neighbour whenever $x\ge p+w+1-V$. If $V\ge w+2$, the two ranges together cover $X$. If $0<V\le w+1$, every label of $Y$ has a neighbour within $w+1$ using one of its two extremes. A singleton opposite factor reduces to the occupied interval sites, whose consecutive gaps are at most $w+1$. [One-sided digit argument](Green33WindowPrefixDigits.lean) · [Two ends](Green33WindowTwoEnds.lean) · [Nathanson, Lemma 7](https://arxiv.org/pdf/1301.6208#page=5)

Bodini and Rivals study exact tilings of finite integer intervals. Finite-group near-factorizations studied by de Caen, Gregory, Hughes and Kreher represent every group element except one exactly once. Here the host interval may be a proper cyclic arc, it may have several holes, and their span controls the result. [Bodini and Rivals](https://www.lirmm.fr/~rivals/PUBLI/FILES/Bodini-Rivals-CPM06.pdf) · [Near-factors of finite groups](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/)

## Two separated holes

The number of holes alone cannot bound the neighbour radius in the finite classification. Take $d\ge2$, $N\ge50d$, and the following labels as cyclic residues.
$$
 X=\{20d,22d\},\qquad
 Y=([0,2d)\setminus\{d\})\ \cup\ ([4d,6d)\setminus\{5d\})\ \cup\ \{3d\}.
$$
The ordered inputs are unique and the image is $[20d,28d)\setminus\{21d,27d\}$. Put $S=X\cup Y$. The attained residue $23d$ has **no** representation in $S+S$ using a label with a positive neighbour distance less than $d$. Its only unordered input is $20d+3d$. The parameter $d$ is arbitrary and the modulus may be made as large as desired. This excludes the finite local characterization for two unconstrained holes. The asymptotic density of all rectangles with two arbitrarily placed holes in critical bases remains open here. [Cyclic counterexample](Green33WindowSeparatedHoles.lean)

## Verification

Lean 4.33.1 independently kernel-replayed 25 notebook modules, including the previous exact-progression limiting theorem. The six new modules report 26 public declarations, and all six public declarations in the refactored digit module retain their standard-axiom audits. The only change to the older proof is to derive its full-interval digit statements using the weaker prefix hypotheses. The current Green declaration's type is checked directly. [Replay instructions](../README.md#replay) · [Preserved exact digit results](Green33ExactTileDigits.lean)

Exhaustive enumeration checked all 32,290 eligible set–width cases in orders 2 through 15 at widths 0 through 4. Exactly 27,166 had a certified output set of positive size. A separate integer search checked all 5,311 normalized factorizations up to length 42 with internal missing sites in one window of width at most three. The live search covered DeepMind, Left to Solve and Open Math Agents, with the exact-interval notebook result as the predecessor. Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents search](https://github.com/lefttosolve2/open-math-agents/issues?q=%22one+hole%22+%22tiling%22) · [Exact interval result](https://github.com/vincentkoc/solved-conjectures/pull/528)
