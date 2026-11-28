# Green 33 · bases robust under shifts of their three residue classes

Let $T\subseteq\mathbb Z/(3q)$ have size $k$. Call $T$ robust if translating each residue class modulo three by an independently chosen multiple of three always leaves a set whose two-fold sumset is the whole group. Repeated summands are allowed.

**Finite obstruction.** Every such set satisfies
$$
8q\le k^2+8.
$$
The additive constant is sharp. In $\mathbb Z/9$, the set $\{0,1,3,4\}$ uses two copies of the kernel basis $\{0,1\}\subseteq\mathbb Z/3$ and attains equality. Every limiting ratio $k/\sqrt{3q}$ along growing robust bases is at least $\sqrt{8/3}$. [Finite theorem and equality case](Green33RobustCyclicThirds.lean) · [Limit bound](Green33RobustThirdsLimit.lean)

**Equivalence.** Green 33 holds if and only if there are growing $q$ and robust sets in $\mathbb Z/(3q)$ with $k/\sqrt{3q}\to\sqrt{8/3}$. Whether this coefficient is attained asymptotically remains open. The unrestricted problem asks for $\sqrt 2$. [Checked equivalence](Green33RobustThirdsLimit.lean) · [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

Choose coordinates in the kernel for each of the three layers, and denote their sets by $B_0,B_1,B_2$. For each label $c$, robustness requires and suffices that $B_c+B_c$ or $B_{c+1}+B_{c-1}$ fills the kernel. In an odd quotient of any order, the same criterion holds with all unordered label pairs in the row. It follows from the exact product for the number of missed combinations of shift and target. A proper support in every pair makes this product positive, even if the kernel has two-torsion. [Row criterion and section coordinates](Green33RobustLayers.lean) · [Product formula](Green33OddRowSlides.lean)

Write $a,b,c$ for the layer sizes. If all three mixed pairs cover, then $ab,bc,ca\ge q$, so $k^2\ge9q$. If two diagonals cover, the smaller one has size $d\le k/2$, and the kernel basis bound gives $2q\le d^2+2$. If only one diagonal covers, of size $d$, the other two mixed rows give $d(k-d)\ge2q$. In particular, for $k^2<9q$ there is a full kernel basis of size
$$
d\le \tfrac12\bigl(k+\sqrt{\max(0,k^2-8q)}\bigr).
$$
At the robust coefficient this upper bound and the kernel basis lower bound squeeze $d/\sqrt q$ to $\sqrt 2$. Conversely, placing copies of any kernel basis in two layers gives a robust set of exactly twice its size, for every positive $q$. [Counting argument and two-copy construction](Green33RobustThirds.lean) · [Kernel basis bound](Green33ReflectionRigidity.lean)

Exhaustive enumeration gave minimum robust sizes $2,4,4,6,6$ at $q=1,2,3,4,5$. There are 27 robust four-element equality examples at $q=3$. For $q\le3$, testing all shifts modulo a common translation also agreed with the row criterion on every subset.

Graham and Sloane study cyclic two-bases and distinguish the distinct-summand convention. Bevan, Erskine and Lewis give an unrestricted construction with the numerical coefficient $\sqrt{8/3}$. The restriction here quantifies over all translations of three fixed residue classes. [Graham–Sloane](https://doi.org/10.1137/0601045) · [Bevan–Erskine–Lewis, Theorem 10(a)](https://arxiv.org/pdf/1506.04962)

Replay the module `Green33RobustThirdsLimit` with the notebook runner. Codex assisted with the formalization. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22robust%22)
