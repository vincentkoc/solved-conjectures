# Freiman maps on smallest sets with no unique sum

Let $p$ be prime. Write $m(p)$ for the least size of a set $A\subseteq\mathbb F_p$ with at least two elements such that every sum has at least two unordered representations from $A$. Repeated summands are allowed. A Freiman 2-map preserves every equality of two pair sums on $A$. Its target here is the same prime field. [Pinned Green 27](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/27.lean).

For every minimizer $A$ and every such map $f$, `Green27ExtremalFreimanMaps.canonical` proves that either $f(x)=sx+b$ on $A$ for some $s,b\in\mathbb F_p$, or

$$m(p)\ \ge\ \frac{(\log p)^2}{2(\log 25)^2}.$$

Consequently, any function witnessing the two bounds in `Green27.green_27.upper` forces *every* Freiman 2-map on *every* minimizer to be affine at every sufficiently large prime. This implication is `Green27ExtremalFreimanMaps.upper_forces_rigidity`. The existence of an improved upper bound and the unrestricted order of $m(p)$ remain open.

## The finite obstruction

If $25^n<p$ and a minimizer admits a non-affine map, then $(n+1)(n+2)\le 2|A|$. Fix a slope $s$ determined by two graph points. The intercept map $x\mapsto f(x)-sx$ identifies those two points. Non-affineness guarantees at least two different intercepts. Its image is smaller than $A$, so it has a uniquely represented unordered sum.

Let $B,C\subseteq A$ be the fibres over that projected pair. A unique ordered mixed sum in $B+C$ would lift to a unique unordered sum in $A+A$. This also holds when the fibres coincide. If both had at most $n$ elements, then $5^{|B\cup C|}\le25^n<p$. The five-bin rectification lemma models the pair equalities on their union in the integers. The two integer minima have a unique mixed sum. Thus every determined direction has a parallel line containing at least $n+1$ graph points. The rectifier comes from two earlier notebook results. [Prime-cycle rectification](https://github.com/vincentkoc/solved-conjectures/pull/156), [simultaneous compression](https://github.com/vincentkoc/solved-conjectures/pull/148).

From a point outside one such line, its $n+1$ points determine distinct directions. Take a rich line in each direction. Two such lines share at most one point, so their union has at least $(n+1)^2-\binom{n+1}{2}$ points. Taking $n=\lfloor\log_{25}(p-1)\rfloor$ gives the real bound.

## Prior work and scope

Bedert constructs sets of size $O((\log p)^2)$ by a Freiman model of the square of a balanced set. Cao and Yuan give a second-logarithm lower bound. Hou and Yang and the pinned account of He give a near-quadratic unrestricted lower bound. The argument here concerns the Freiman maps of **cardinality-minimizing** sets. A midpoint condition alone would cover only diagonal sums. [Bedert](https://arxiv.org/abs/2303.15134), [Cao and Yuan](https://arxiv.org/abs/2608.06728), [Hou and Yang](https://arxiv.org/abs/2610.09349), [pinned lower-bound comparison](https://github.com/google-deepmind/formal-conjectures/pull/6969).

The host and LTS searches include the original issue, the known upper-bound formalization, the accepted finite modular-rank formula, and the five-/four-bin previous-lower-bound proofs. The modular-rank record gives a finite evaluation of the minimum. Here the conclusion is an eventual structural restriction on minimizers under an asymptotically improving upper bound. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1562), [known upper bound](https://github.com/google-deepmind/formal-conjectures/pull/4549), [rank formula](https://github.com/lefttosolve2/open-math-agents/pull/48314), [previous lower bound](https://github.com/lefttosolve2/open-math-agents/pull/585), [four-bin proof](https://github.com/lefttosolve2/open-math-agents/pull/128353), [LTS host](https://lefttosolve.com/p/Green27.green_27.upper).

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed six new modules (21 named reports) and two published rectification modules (five named reports). All 26 named reports matched the development objects and the independently elaborated comparison against the pinned host. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The comparison covered 282 pinned sources and 1,410 object components. Finite checks covered 7,100 non-affine partial graphs over the field of five elements and 156,500 lifts of isolated mixed sums. All 154 affine-normalized minimizers at primes 3, 5, 7, 11, 13 and 17 had a two-dimensional space of Freiman maps, including the constants.
