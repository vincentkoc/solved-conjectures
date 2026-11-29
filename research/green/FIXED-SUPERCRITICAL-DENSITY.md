# Exact codimension two at fixed square-root densities

Let $F(n,\alpha)$ be the largest affine dimension guaranteed in $A+A$ for every $A\subseteq\mathbb F_2^n$ of density at least $\alpha$. For each fixed coefficient
$$
\frac{1}{\sqrt{2\pi}}<c<\sqrt{\frac{3}{4\pi}},
$$
all sufficiently large $n$ satisfy $F(n,1/2-c/\sqrt n)=n-2$. For example, $c=3/7$ works. Every qualifying double contains a linear subspace of codimension at most two, and the Hamming ball supplies the upper bound on the affine guarantee. The [closed endpoint theorem](CLOSED-SQUARE-ROOT-ENDPOINT.md) covers $c=\sqrt{3/(4\pi)}$ in every dimension from four. The full density interval giving $n-2$ remains open. [Fixed coefficients](Green51FixedSupercriticalDensity.lean) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Set $h_j=1/2-\binom{2t}{t}/(2\cdot4^t)$ for $t=\lfloor j/2\rfloor$. The finite interval is
$$
h_{2\lfloor n/3\rfloor}<\alpha\le h_n
\quad\Longrightarrow\quad F(n,\alpha)=n-2 \qquad(n\ge2).
$$
In dimension 1,024 it reaches $h_{682}<\alpha\le h_{1024}$. The same finite theorem gives exact dimension $n-2$ at $1/2-1/\sqrt{2\pi(n-b\log_2n)}$ for **every** fixed $b>0$ once $n$ is sufficiently large. The earlier interval covered $0<b<2$. [Finite interval](Green51ThirdDimensionInterval.lean) · [Wallis bounds](Green51CriticalWindow.lean) · [Earlier logarithmic interval](TWICE-LOGARITHMIC-DENSITY.md)

## Why the dimension ratio is enough

Let $D$ be the directions outside $A+A$. A linear functional equal to one on $D$ already gives a kernel in the double. Otherwise take a shortest odd zero-sum circuit $C\subseteq D$ of length $g$. Erase one point $p$ of $C$ and extend the remaining $g-1$ independent directions to a basis of the span of $D$. Write $Z$ for the added directions and $e=|Z|$. Each $x\in D$ has an odd-length presentation using $S_x\subseteq C$ and $Q_x\subseteq Z$. [Circuit basis and presentations](Green51OddCircuitBasis.lean)

For a subfamily $U$ of directions, let $S(U)$ and $Q(U)$ be the symmetric differences of its supports. The elements of $S(U)$ have the same binary sum and cardinality parity as the list consisting of $U$ and $Q(U)$. A shorter list would combine with $C\setminus S(U)$ to contradict the minimality of $C$. Thus $|S(U)|\le |U|+|Q(U)|$. Average over all subfamilies $U\subseteq T$. Each coordinate occurring anywhere in $T$ occurs with odd parity exactly half the time, by toggling one direction that uses it. Consequently
$$
\left|\bigcup_{x\in T} S_x\right|
 \le |T|+\left|\bigcup_{x\in T} Q_x\right|
 \le |T|+e .
$$
[Shortest-circuit inequality](Green51CircuitContraction.lean) · [Half-incidence identity](Green51ParitySupportMean.lean) · [Union bound](Green51CircuitUnionBudget.lean)

Greedily remove pairs of coordinates in $C\setminus\{p\}$ that occur together in a support $S_x$. If $r$ disjoint pairs are removed, at most $r$ directions cover all $2r$ coordinates, giving $r\le e$. At least $g-1-2e$ marked coordinates remain, their number is even, and every support contains at most one. Each mark gives a linear functional on the ambient space that vanishes on $x\in D$ exactly when its support contains that mark. The circuit realizes the all-ones word and each word with one zero. Any two marks therefore give a common kernel disjoint from $D$. In particular, ambient dimension $n$ and odd girth $g$ with $2n<3(g-1)$ suffice. [Pair removal](Green51CircuitCoordinateMatching.lean) · [Linear functionals](Green51ReadCircuitCoordinates.lean) · [Projected words and four-colouring](Green51ProjectedCircuit.lean)

The density inequality $\alpha>h_{2s}$ forces $g\ge2s+3$, so $n\le3s+2$ suffices. Sanders studied the near-half regime, Kohlmeyer and Kruer established bounded codimension for every fixed square-root coefficient, and Faldor formalized their result. Beaudou, Naserasr and Tardif study projective cubes in binary Cayley graphs and homomorphisms between them. The statements above give an exact guaranteed dimension on the displayed interval, and an explicit family of linear coordinates. [Density and odd girth](Green51LogDensityWindow.lean) · [Sanders](https://arxiv.org/abs/1003.5649) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Faldor](https://github.com/lefttosolve2/open-math-agents/pull/5448) · [Beaudou, Naserasr and Tardif](https://arxiv.org/abs/1502.00776)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51FixedSupercriticalDensity` from the pinned Formal Conjectures checkout.
