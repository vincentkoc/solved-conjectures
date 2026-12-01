# State width and ordered representations in an asymptotic two-basis

Let $A\subseteq\mathbb N$ be an asymptotic additive basis of order two. Fix a base $b\ge2$. Suppose that, for every length $L$, a program of width $W(L)$ recognizes membership in $A$ from the $L$ base-$b$ digits of a number, read least significant first. Input words include all leading zeroes needed to reach the specified length. The initial state, accepting states and transitions may depend on $L$, and inside a program the transition may depend on the position. If $W(L)=b^{o(L)}$, the ordered representation function has infinite limsup. The Lean hypothesis for the width bound is that for every natural $k$, eventually $W(L)^k\le b^L$. [Pinned Erdős 28](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/28.lean) · [Digit-program theorem](Erdos28SubpolynomialDigitPrograms.lean)

## A finite bound on width

Group the digits into $t\ge1$ blocks of radix $B$. Write $X=B^t$ and suppose a width-$w$ layered program recognizes $A$ on $[0,X)$. Block transitions may be nondeterministic. If $r_A(z)<2^{h+1}$ for every $z<2X$, then
```math
|A\cap[0,X)|\le w^{t-1}B^h.
```

Every value below $X$ has a unique word of length $t$, and the sum of two such values is below $2X$. The program chooses $t-1$ intermediate states. Once these states are fixed, the admissible blocks form a Cartesian product. If $r$ blocks have two or more choices, pick two symbols on each of them. Switching any subset of those blocks between two words preserves their sum and gives $2^r$ distinct ordered pairs. Thus $r\le h$, and each nonempty product has at most $B^h$ words. Different accepting paths may overlap. Counting their union gives the stated bound. [State rectangles](Erdos28LayeredStateRectangles.lean) · [Literal ordered counts](Erdos28ComplementaryDigitSwitches.lean)

The same proof counts distinct rich sums. In a nonempty rectangle with $r$ nonsingleton blocks, reserve any $a$ of them for switches. Varying the first summand on the other $r-a$ blocks produces at least $2^{r-a}$ different sums, each with at least $2^a$ ordered representations. The contribution of a repeated summand is counted once, as in the pinned antidiagonal. [Multiple rich sums](Erdos28MultipleRichSums.lean)

If $A+A$ covers every $z\ge C$, then $X\le C+|A\cap[0,X)|^2$. For $t=4h+4$ and $2C\le X$, a width-$w$ digit program on $(4h+4)\ell$ digits with $B=b^\ell$ must satisfy $B^{h+2}\le2w^{4h+3}$ under the same representation cap. This forces width polynomial in $X$ at those lengths for fixed $h$. The proof groups consecutive digit transitions without increasing the number of states. [Finite width cost](Erdos28WindowCoverWidth.lean) · [Compilation of digit transitions](Erdos28CompiledDigitLayers.lean)

## Scope and earlier work

Albayrak proved the Erdős–Turán conclusion for automatic additive bases of every order at least two, with polynomially large two-term representation counts along an infinite sequence. Her proof uses a repeated pair of equal-length blocks from a single automaton. Bell, Hare and Shallit characterized the automatic sets forming additive bases. The finite width bound here applies to nonuniform programs, including those with a growing state set and position-dependent transitions. The unrestricted Erdős–Turán conjecture remains open. The Li–Zhang density refinements and OMA's insertion bound concern different hypotheses. [Albayrak, *Sparse Automatic Sets*, Theorem 74](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a97580ef-1d3d-4237-afab-fc39bc8256e0/content#page=71) · [Bell–Hare–Shallit](https://arxiv.org/abs/1710.08353) · [DeepMind density discussion](https://github.com/google-deepmind/formal-conjectures/issues/8287) · [OMA insertion bound](https://github.com/lefttosolve2/open-math-agents/pull/5250)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed nine modules at the original pin. All 53 named axiom reports matched the development audit and used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison checked the original cofinite-sumset hypothesis, the ordered antidiagonal, the extended-natural limsup, both finite width bounds and the rich-sum count. A separate enumeration checked 607 nonempty digit boxes and 65,536 three-bit nondeterministic programs. From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Erdos28SubpolynomialDigitPrograms Erdos28MultipleRichSums)`.
