# Green 33 · a sharp survival bound for growing quotient orders

Let $T\subseteq\mathbb Z/N$ be a full two-basis. Let $m\mid N$, and translate each of its $m$ residue classes independently by a uniform multiple of $m$. Write $Y$ for the fraction of the group covered by the resulting sumset. Along **every** family with $N,m\to\infty$ and $|T|/\sqrt N\to\sqrt2$, for every $\varepsilon>0$,
$$
\Pr\{Y\le 1-1/e-\varepsilon\}\longrightarrow0.
$$
The quotient may be even, and the kernel may have bounded order. On every such family $Y-\mathbb E Y\to0$ in probability. [Survival and concentration theorems](Green33GrowingSlideVariance.lean)

**Conditional sharpness on the same bases.** Green 33 holds if and only if one can choose full critical witnesses with two nested growing quotient orders. At the coarser quotient of order $2r+1$, coverage converges in probability to $1-1/e$. At the finer quotient, a multiple of $2r+1$, every shift gives strict full coverage. The fine kernel also grows. Thus the threshold cannot be increased for all such families if Green 33 holds. The existence of a critical family remains open. [Equivalence](Green33NestedSlideExtremes.lean) · [Pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

**Finite bounds.** For any subset $T$ of a finite abelian group with cyclic quotient, let $X$ be its set of sums using two different quotient labels. Write $k=|T|$, $N$ for the group order, and $b_j$ for the number of elements in layer $j$. Then
$$
\mathbb E Y\ \ge\ (1-1/e)\frac{|X|}{N},
\qquad
\operatorname{Var}(Y)\ \le\ \frac{k^2}{4N^2}\sum_j b_j^2.
$$
If $T$ is full and $m=2r+1$, including $m=1$, the same-layer pair can also be counted and $\mathbb E Y\ge 1-(1-1/(r+1))^{r+1}$. This last bound needs no hypothesis on $k$. [Cross-sum bound](Green33CrossSlideMean.lean) · [Odd-order bound](Green33OddSurvivalFloor.lean)

For each target row $c$, the distinct-label pairs $\{i,c-i\}$ form a matching. In each pair, changing one of its two shifts to the corrected target coordinate is an involution of the whole shift space. Thus the probability of missing all its block supports is a product of miss fractions. If their union originally covers a fraction $u$ of the row, their shifted expected coverage is at least $(1-1/e)u$. For odd $m$, the existing full-row formula admits the arithmetic–geometric mean bound above. [Coordinate count](Green33SlideSurvivalFloor.lean) · [Full-row formula](Green33OddRowSlides.lean)

Every sum outside $X$ in a full basis uses a same-layer pair, giving $N-|X|\le\sum_j b_j^2$. The character bound for full critical bases gives $b_j\le k/m+\sqrt{k^2+2k-2N}$ uniformly in $j$. Summing $b_j^2$ and using $m\to\infty$ yields $\sum_j b_j^2=o(N)$. In particular $|X|/N\to1$. [Layer estimate and limits](Green33GrowingCrossDensity.lean) · [Fourier estimate](Green33QuotientLayerBalance.lean)

Changing only layer $j$ can change the number covered by at most $kb_j$. Conditioning on one coordinate at a time bounds the variance by one quarter of the sum of squared coordinate oscillations. Applying this to $Y$ gives the finite variance estimate and then the stated probability bound. The independent-coordinate variance argument is classical. [Finite product proof](Green33FiniteProductVariance.lean) · [Steele, *An Efron–Stein Inequality for Nonsymmetric Statistics*](https://doi.org/10.1214/aos/1176349952)

For sharpness, apply the robust progression lift with the fine order constrained to be a multiple of each prescribed $2r+1$. For each fixed $r$, the previously proved fixed-quotient concentration theorem applies along that lifted family. Selecting sizes with error tending to zero gives the two laws on a single sequence. [Robust construction](ROBUST-PROGRESSION-LIFTS.md) · [Fixed-quotient concentration](ODD-SLIDE-CONCENTRATION.md)

An independent enumeration checked 10,128 subsets at quotient/kernel orders $(2,2),(2,3),(3,2),(3,3),(4,2),(4,3),(5,2),(6,2)$ and 265,184 shifts modulo common translation. It verified both finite inequalities, and the odd-order bound on the full inputs with odd quotient. There were 5,275 full bases and 2,803 subsets with positive variance.

Replay `Green33NestedSlideExtremes Green33OddSurvivalFloor` with the notebook runner. Codex assisted with the Lean proofs. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22survival%22)
