# Codimension two for logarithmic shifts below twice the base-two logarithm

Let $F(n,\alpha)$ be Green’s largest affine dimension guaranteed in $A+A$ for every set $A\subseteq\mathbb F_2^n$ of density at least $\alpha$. For each fixed $0<c<2$ and all sufficiently large $n$,
$$
F\!\left(n,\frac12-\frac{1}{\sqrt{2\pi(n-c\log_2 n)}}\right)=n-2.
$$
Every such double contains a linear subspace of codimension at most two. A Hamming ball bounds the guaranteed affine dimension from above. This extends the notebook’s earlier range $0<c<1$. The [fixed-coefficient theorem](FIXED-SUPERCRITICAL-DENSITY.md) extends this to every fixed $c>0$. The full density interval with guarantee $n-2$ remains open. [Logarithmic shift](Green51TwiceLogarithmicShift.lean) · [Previous interval](GIRTH-DENSITY-WINDOW.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

## Finite bounds

Set $h_m=\tfrac12-\binom{2j}{j}/(2\cdot4^j)$ with $j=\lfloor m/2\rfloor$. Suppose $n\ge2$, $s,e\ge0$, $n\le 2(s+1)+e$, and
$$
4(e+1)2^e\binom{e+1}{2}<\binom{2(s+1)}2.
$$
Then $h_{2s}<\alpha\le h_n$ implies $F(n,\alpha)=n-2$. For example, $n=1024$, $s=507$, $e=8$ give dimension $1022$ throughout $h_{1014}<\alpha\le h_{1024}$. The earlier finite test reaches down to $h_{1016}$ in this dimension. [Finite theorem and checked example](Green51ContractedDensityInterval.lean)

For every $n\ge16$, take $k=\lfloor\log_2 n\rfloor$, $j=\lfloor\log_2(k+2)\rfloor$, and $e=\max(0,2k-3j-15)$. The criterion holds with $s=\lfloor(n-e-1)/2\rfloor$. This gives a finite interval with width $2\log_2 n-3\log_2\log_2 n+O(1)$ in the dimension parameter. The Wallis bounds convert this interval into the displayed square-root density. [Finite width](Green51DoubleLogWidth.lean) · [Wallis bounds](Green51CriticalWindow.lean)

## Why pairs of coordinates suffice

Let $D$ consist of the missing directions. If a linear functional equals one on $D$, its kernel suffices. Otherwise take a shortest odd zero-sum circuit $C\subseteq D$ of length $g$. The span $W$ of $C$ has rank $g-1$. Write $e$ for an upper bound on the rank outside $W$. The density bound gives $g\ge2(s+1)+1$. [Odd girth from density](Green51LogDensityWindow.lean) · [Circuit coordinates](Green51OddCircuitBasis.lean)

Call a translation $y$ dense when $y+C$ contains at least $4(e+1)+1$ directions of $D$. All dense translations span a subspace $K$ disjoint from $W$, and $D\cap(K+W)\subseteq K+C$. To see the source of this rigidity, take a subset $S\subseteq C$ and a word in $D$ of the same parity and sum. Combining the word with $C\setminus S$ shows that the word has length at least $|S|$. When the presentation also uses dense translations, first choose distinct circuit elements to turn them into directions. Apply the length bound, then choose the elements again outside $S$. The second application bounds $|S|$ by the number of letters other than dense translations. [Parity-preserving contraction](Green51DenseCircuitTranslations.lean) · [Transverse span](Green51AllDenseCenters.lean)

Every coset of $W$ with at least five directions lies in a translate of $C$ within that coset, by the earlier circuit-slice argument based on Geelen’s proof. Thus each coset outside $K+W$ contains at most $4(e+1)$ directions. There are at most $4(e+1)2^e$ exceptions. After extending bases of $W$ and $K$ by elements of $D$, each exception has a presentation with at most $e+1$ circuit letters. [Geelen, proof of Theorem 1.1](https://arxiv.org/abs/1401.5769) · [Circuit slices](Green51RichCircuitSlices.lean) · [Exceptional directions](Green51ExceptionalDirections.lean) · [Short presentations](Green51AdaptedCircuitWords.lean)

Erase one point of $C$ to produce a basis of $W$. The strict binomial inequality leaves two basis elements that never occur together in the chosen exceptional presentations. For each marked element choose a coordinate that vanishes on $K$ and at that element and equals one on the remaining circuit points and the additional basis directions. At least one coordinate is one on every element of $D$. Their common kernel therefore lies in $A+A$. [Pair count](Green51AvoidMarkedPair.lean) · [Linear four-colouring](Green51ContractedCircuitColouring.lean)

Sanders studied the near-half density regime. Kohlmeyer and Kruer bounded the codimension for any fixed coefficient of $1/\sqrt n$, and Faldor formalized that theorem. The result here determines the exact dimension for the stated moving densities. [Sanders](https://arxiv.org/abs/1003.5649) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Faldor’s formalization](https://github.com/lefttosolve2/open-math-agents/pull/5448)

From the pinned Formal Conjectures checkout, run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51TwiceLogarithmicShift`.
