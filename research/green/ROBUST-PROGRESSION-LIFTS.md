# Green 33 · critical bases with independently translatable progression layers

Green 33 is equivalent to its restriction to an explicit family of cyclic bases. The quotient and kernel orders both grow. Every occupied quotient layer is a single arithmetic progression of the same size, and every independent translation of the layers preserves **strict** two-fold coverage. Both the prescription of a divisor of every quotient order and any prescribed lower growth rate for the kernel are allowed. Existence at the coefficient $\sqrt2$ remains conditional on Green 33. [Equivalence](Green33CriticalProgressionLifts.lean) · [Pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

Let $A\subseteq\mathbb Z/m$ be any strict two-basis of size $k$. Number its elements from $0$ to $k-1$, set $s=k!$, and choose any positive $\ell$. Write $Q=s\ell+1$. In $\mathbb Z/(mQ^2)$, the occupied residue classes modulo $m$ are precisely the labels in $A$. In coordinates identifying the kernel with $\mathbb Z/Q^2$, layer $i$ is a translate of
$$
\{(s+iQ)t:0\le t<s+Q\}.
$$
The step is a unit modulo $Q^2$ and $s+Q\le Q^2$, so these are $s+Q$ distinct points. Different occupied layers have cross-sum equal to their entire target fibre. Translating the layers independently preserves that equality. Strictness of the seed gives distinct layers for every quotient target, hence distinct physical summands. The section need not be a homomorphism, and $m$ may share factors with $Q$. [Progression and cross-sum proofs](Green33RobustProgressionLift.lean) · [Cyclic realization](Green33RobustCyclicLift.lean)

The explicit lift $T$ has size $k(s+Q)$ and normalized size
$$
\frac{|T|}{\sqrt{mQ^2}}=\frac{k}{\sqrt m}\left(1+\frac{s}{Q}\right).
$$
Given Green 33, select growing strict seeds approaching $\sqrt2$, with all seed orders divisible by any fixed $D$. Choose $\ell_i\ge i+1$ so that $Q_i$ exceeds any given function of $m_i$. Then $s_i/Q_i\le1/(i+1)$ and the lifted coefficient also tends to $\sqrt2$. Taking the zero shift in any such critical family gives the reverse implication. [Strict seeds at prescribed divisors](Green33DivisibleOrder.lean) · [Ordinary-to-strict equivalence](Green33StrictReduction.lean)

For the seed $\{0,1,2\}\subseteq\mathbb Z/3$ and $\ell=1$, the lifted set has 39 points in order 147. Enumeration checked strict coverage under all 2,401 shifts modulo a common translation. The seed $\{0,1,2,3\}\subseteq\mathbb Z/5$ at $\ell=1$ gives 196 points in order 3,125. Its six cross-sums each fill the 625-element kernel despite the common factor five.

The progression-pair construction comes from the notebook's earlier strict-cover lift. The result here gives robustness under all independent shifts, the exact size of each occupied layer, and the equivalence for growing quotients and kernels. At any fixed odd quotient of order at least three dividing all the ambient orders, the earlier concentration theorem still forces the surviving fraction to vanish for the same critical witnesses. [Progression-pair construction and sources](Green33StrictCoverLift.lean) · [Fixed-quotient concentration](ODD-SLIDE-CONCENTRATION.md)

Replay `Green33CriticalProgressionLifts` with the notebook runner. Codex assisted with the Lean formalization. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22progression%22)
