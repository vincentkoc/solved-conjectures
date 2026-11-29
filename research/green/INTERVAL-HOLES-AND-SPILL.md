# Green 33 · direct interval rectangles with holes and spill

Let $A\subseteq\mathbb Z/N$ have size $k$ and fix any partition into parts $A_i$. For a pair of parts $X,Y$ and a translated interval $I$ of any length $L\le N$, write $c=|(X+Y)\cap I|$ and $e=|\{(x,y)\in X\times Y:x+y\notin I\}|$. The pair qualifies if addition is injective on $X\times Y$ and some $I$ satisfies
$$
 L-c\le h,\qquad e\le s,\qquad e<\binom c2 .
$$
Let $H$ count distinct residues in the union of **all** qualifying sums $X+Y$, including their sums outside $I$. The same partition is used throughout. The lengths, positions and number of intervals may vary freely. For fixed $h,s$ and any integer $q\ge2$ with $\binom q2>s$, every family with $N\to\infty$ and $k/\sqrt N\to\sqrt2$ satisfies
$$
 \limsup H/N\le 1-\frac{1}{h+q}.
$$
In particular exact direct intervals of length at least two account for at most half the group asymptotically. In a full basis, every representation of each remaining residue uses a pair outside this class. The result about partitions holds for arbitrary sets at the stated size. Existence of full bases at the critical size remains open. [All-length estimate](Green33IntervalBoundaryLimit.lean) · [Green 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.33)

## Finite bounds

Put $C=h+q$. For arcs with $2L\le N+1$ there is one colouring with $C$ colours for all admissible pairs, giving $2CH+k^2\le Ck^2$. For all lengths together the proof gives the alternative
$$
 2CH+k^2\le Ck^2
 \quad\text{or}\quad
 4H\le k^2+4\max(0,k^2+4h-2N).
$$
Consequently, if $\delta\ge0$ and $k^2\le(2+\delta)N$, the explicit ceiling is $H/N\le1-1/C+5\delta/4+4h/N$. These estimates allow budgets depending on $N$. One always admissible choice is $q=\lfloor\sqrt{2s}\rfloor+2$. The test $e<\binom c2$ uses the actual counts. It holds automatically when $L\ge2$, $300|X||Y|\le301L$ and $300c\ge299L$, the relative-efficiency tests from the earlier notebook result. [Finite alternative](Green33IntervalBoundaryLimit.lean) · [Budget and efficiency lemmas](Green33IntervalBoundaryPalette.lean) · [Earlier result](INTERVAL-SCALE-OBSTRUCTION.md)

Take the prefix of the witnessing arc of length $m=\min(L,h+q)$. If it contains $b$ occupied sites, then $\binom b2>e$. Choose one input for each such site. Assume neither part has any positive forward difference less than $m$. The selected rows and columns are then distinct. For each pair of chosen inputs, one of their two crossed inputs must land outside the arc. Indeed, if both land inside, the sums of their two cyclic offsets agree as integers because $2(L-1)<N$. This gives a positive difference less than $m$ in one part. Orient each unordered pair towards one outside input. Its row and column identify the original two indices, forcing $e\ge\binom b2$. [Crossed inputs](Green33IntervalBoundaryRectify.lean) · [Prefix count](Green33IntervalBoundaryPalette.lean)

Colour each part by its least positive forward difference smaller than $C$ and $N$, or by zero if it has none. The preceding argument supplies a difference in at least one part. Injectivity precludes the same nonzero difference in both parts, so their colours differ. Counting ordered pairs between colour classes gives the first finite inequality. For a long arc with part sizes $p,b$, the inequality $pb+h\ge L>(N+1)/2$ leaves few unused labels $u=k-p-b$. Every other output uses one of those labels or belongs to the same $p$ by $b$ rectangle. Thus $H\le pb+uk$, and $uk\le k^2+4h-2N$ follows from $4pb\le(p+b)^2$. [Colour separation](Green33IntervalBoundaryGaps.lean) · [Pair count](Green33IntervalSignatureCount.lean) · [Long arcs](Green33IntervalBoundaryLimit.lean)

## What the examples measure

For $M\ge d\ge1$ take $X=(d+1)[0,d)$ and $Y=d[0,M)$ in a modulus $N\ge2(d+1)(d+M)$. The input map is injective. The full interval $[d(d-1),dM)$ is covered, precisely $d(d-1)$ inputs land outside it, and neither part has a positive difference below $d$. Increasing $M$ makes the covered interval arbitrarily long for fixed $d$. This proves that the square-root order in $s$ is necessary for a guaranteed short difference, with zero holes. Optimal constants in the density bound for positive spill remain open here. In $\mathbb Z/13$, the checked pair $\{0,5,10\},\{0,2,4,6\}$ fills the twelve consecutive sites starting at $9$ with unique inputs. Neither part has a unit difference. This explains the separate proof for long intervals. [Both examples](Green33IntervalStaggered.lean)

Bodini and Rivals study exact direct tilings of finite integer intervals, and Nathanson gives a proof of de Bruijn's classification of additive systems. The estimates here concern the union from one cyclic partition, with a quantitative allowance for unoccupied sites and outside inputs. [Bodini and Rivals](https://www.lirmm.fr/~rivals/PUBLI/FILES/Bodini-Rivals-CPM06.pdf) · [Nathanson](https://arxiv.org/abs/1301.6208)

## Pinned statement and checks

The theorem `green_iff_all_length_density` preserves the ordinary sumset, positive moduli, frequent quantifier and absolute $\sqrt2$ tolerance of the pinned statement. Its witnesses obey the finite density ceiling with error $\varepsilon+4h/N$ simultaneously for every partition and all $h,s,q$ meeting the conditions above. The source directly checks the type of `Green33.green_33` against `OrdinaryLimit`. [Lean comparison](Green33IntervalBoundaryLimit.lean) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

At $N=8$, enumeration checked every partition of every subset at the five $(h,s)$ budgets $(0,0),(1,0),(0,1),(2,3),(1,5)$. Of 105,735 partition–budget cases, 58,698 had a qualifying sum and 11,754 gained a residue when long intervals were included. All satisfied both the short-interval count and the all-length alternative. Lean 4.33.1 independently kernel-replayed eleven notebook modules. All thirty public declarations in the five new modules passed the standard-axiom audit. [Replay instructions](../README.md#replay)

The live search found the DeepMind statement issue and its merged formalization, the unsolved Left to Solve entry, the earlier personal finite-scale result, and no matching bounded-spill proof in Open Math Agents. Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents search](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22interval%22) · [Previous personal result](https://github.com/vincentkoc/solved-conjectures/pull/514)
