# Green 33 · which sums can exact progression rectangles explain?

Let $S\subseteq\mathbb Z/N$ have $k$ labels, and let $D$ be any collection of invertible steps. A residue is explained when it lies in $X+Y$ for some $X,Y\subseteq S$ with injective ordered addition, where $X+Y$ is exactly a translated progression of length $2\le L\le N$ in a direction $d\in D$. The two sets may overlap, and the witnesses, origin, length and direction may change at every residue. Call the set of explained residues $H_D$. Let $T_D$ consist of labels in $S$ with a neighbour in $S$ at distance $+d$ or $-d$ for some $d\in D$.

**If $N\ge2$ and $3(k+1)^2\le8N+4$, then $H_D=T_D+S$.** Every explained residue already has a witness with two labels in one summand and a singleton in the other. Conversely every sum using a marked label has such a witness. This identifies the union over all admissible lengths using only the labels and their neighbours. [One direction](Green33ExactTileDirections.lean) · [Exact menu identity](Green33ExactTileBudgets.lean)

Along every family with $N\to\infty$, $k/\sqrt N\to\sqrt2$ and $|S+S|/N\to1$, write $r_D=|S\setminus T_D|$. Uniformly over *all* direction sets, including growing and data-dependent ones,
$$
 \frac{|H_D|}{N}+\frac{r_D^2}{2N}=1+o(1).
$$
Thus explaining almost all sums is equivalent to leaving $o(k)$ labels without an allowed neighbour. For any bounded number of directions, $|H_D|=o(N)$. In particular no positive fraction of a critical cyclic basis can be explained by exact intervals in one chosen invertible direction. These statements apply to every density-one sumset of critical size. The existence of the ordinary full bases in Green 33 remains open. [Uniform limits and pinned equivalence](Green33ExactTileLimit.lean) · [Previously checked translate bound](Green33TranslateOverlap.lean)

## Finite counts

Put $P(j)=\binom{j+1}{2}$ and $E=P(k)-|S+S|$. The diagonal contributes one unordered pair per label. In the same size range,
$$
 |S+S|\ \le\ |H_D|+P(r_D)\ \le\ P(k).
$$
Indeed the unordered pairs of unmarked labels can contribute at most $P(r_D)$ residues, and all other residues need a marked input. Conversely every explained residue uses an unordered pair outside those $P(r_D)$ pairs. The difference between the upper and lower counts is exactly $E$, independently of the choice of directions. [Marked-sum inequality](Green33ExactTileUnmarked.lean)

If $t_d=|\{x\in S:x+d\in S\}|$, then
$$
 |H_D|\le2k\sum_{d\in D}t_d,\qquad |H_D|^2\le4k^2|D|^2(4E+k).
$$
The second estimate uses the finite collision inequality $t_d(t_d-1)\le4E$. In particular, if $k^2\le aN$, $N\le b|H_D|$ and $E\le ck$ for natural $a,b,c$, then $k\le4a^2b^2(4c+1)|D|^2$. Explaining a positive fraction with linear excess therefore needs $\Omega(\sqrt{k})$ directions for fixed constants, or $\Omega(N^{1/4})$ at critical size. Optimality of this exponent is open here. [Finite direction bounds](Green33ExactTileBudgets.lean) · [Collision estimate](Green33TranslateOverlap.lean)

## Why a two-site witness suffices

First take unit step $1$. Ordered injectivity implies $|X\cap Y|\le1$, as two shared labels can be swapped. Hence $4L=4|X||Y|\le(k+1)^2$. Translate each factor by its input for the initial residue. Both normalized sets contain zero and have coordinates in $[0,L)$. When $3L\le2N+1$, they tile the same interval in the integers. Indeed, if some $a+b\ge N$, the target $t=2L-N-1$ lies in the interval. A wrapping pair has offset below $t$. For a nonwrapping pair $u+v=t$, either one of $u+b,a+v$ wraps, forcing $u$ or $v$ above $t$, or both belong to $[0,L)$, giving $u+v<t$ after subtraction of $a+b$. This contradicts coverage at $t$. [Size bound](Green33ExactTileOutputs.lean) · [Rectification](Green33ExactTileLift.lean)

The threshold has an infinite boundary example with distinct ordered inputs. At $N=3m+1$, $m\ge1$, take $X=\{0,2m+1\}$, $Y=\{0\}\cup[m+1,2m]$. Their sums modulo $N$ tile $[0,2m+2)$ with unique inputs and some ordinary sums wrap. This is the first length excluded by $3L\le2N+1$ in each of these orders. The example concerns rectification after centring at zero. [Winding family](Green33ExactTileLift.lean)

For an integer factorization $X\oplus Y=[0,L)$, orient so $1\in X$. If $Y$ has a positive element, let $g$ be its least one. Then $g\ge2$, $[0,g)\subseteq X$, and the first digit block in de Bruijn’s additive-system argument gives $Y\subseteq g\mathbb N$ and full blocks in $X$. In the finite proof, membership at $jg$ agrees with membership at $jg+i$ for $i<g$ below the first nonmultiple of $g$ in $Y$. A hypothetical first nonmultiple $jg+i$ gives a second representation by transferring an earlier block, or by comparing $jg+g$ with $(g-i)+(jg+i)$. Each label of $X$ therefore has a neighbour, including in the last block since $x+g<L$. If $Y$ is a singleton, $X$ itself is an interval. Bodini and Rivals treat exact interval tilings, and Nathanson gives the first digit block as Lemma 7 in his proof of de Bruijn's classification. [Finite digit proof](Green33ExactTileDigits.lean) · [Bodini and Rivals](https://www.lirmm.fr/~rivals/PUBLI/FILES/Bodini-Rivals-CPM06.pdf) · [Nathanson, Lemma 7](https://arxiv.org/pdf/1301.6208#page=5)

Transfer adjacency back to the cyclic labels and normalize any invertible $d$ by multiplying by $d^{-1}$. The opposite inclusion uses $\{a,a+d\}+\{b\}$ whenever $a,a+d,b\in S$. The unmarked-label law follows from the finite sandwich because $P(k)/N\to1$ and $k/N\to0$. The previous result for holes and spill applies to a fixed partition. The exact identity here permits a fresh choice of overlapping subsets for every sum and requires equality with the progression. [Cyclic transfer](Green33ExactTileDirections.lean) · [Previous partition theorem](INTERVAL-HOLES-AND-SPILL.md)

## Verification and scope

The theorem `green_iff_sparse_progressions` keeps the pinned frequent quantifier over positive orders, ordinary coverage and absolute $\sqrt2$ tolerance. A single witness for each order obeys both uniform bounds for every $D$. The module checks the upstream declaration's type directly. Lean 4.33.1 independently kernel-replayed nineteen notebook modules. All 37 public declarations in the seven new modules passed the standard-axiom audit. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Checked equivalence](Green33ExactTileLimit.lean) · [Replay instructions](../README.md#replay)

Enumeration over $2\le N\le14$ checked all 8,087 sets satisfying the finite size condition and all 62,217 single-direction cases. Of these, 46,954 had a nonempty output set. Summand subsets were allowed to overlap. A further 205,930 direction menus, taking one representative per sign pair, satisfied the unordered-pair sandwich and the squared excess bound. Live searches covered the DeepMind statement issue and PR, Left to Solve, Open Math Agents and the personal notebook. Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22rectangle%22) · [Previous personal result](https://github.com/vincentkoc/solved-conjectures/pull/524)
