# Factorial deficits in both halves after deleting windows

For an odd prime $p$, take $h=(p-1)/2$ and either $J=\{1,\ldots,h-1\}$ or $J=\{h+1,\ldots,p-1\}$. For a set of indices $S$, let $D_p(S)=|S|-|\{j!\bmod p:j\in S\}|$. Fix $\varepsilon>0$. There is a $\gamma>0$ such that every sufficiently large integer $X$ admits an integer
$$
 H\ge\exp\!\left(\exp\!\left(\gamma T/\log T\right)\right),\qquad T=\log\log X,
$$
and more than $H$ primes $p\le X$ for which the following holds in **both halves**. Delete any finite family $\mathcal W$ of sets of indices, each of diameter at most $H$. For $S=J\setminus\bigcup\mathcal W$,
$$
 T \le \bigl(D_p(S)+|\mathcal W|\bigr)
 \bigl(\log T-\log\log T+\log 8-3+\varepsilon\bigr).
$$
The same $H$ works for all counted primes. Both the half and the deletions can depend on the prime. The empty family gives the bound in each entire half. [Quantified theorem](Erdos478AbundantRobustHalves.lean) · [Exact finite witness](Erdos478RobustHalfWitness.lean)

## How the collisions divide

At a prime where the first $n$ even gap polynomials split with simple roots, gap $2r$ has exactly $2r$ eligible starts once $p>(2n)!$. Wilson's identity reflects a collision $[i,i+2r]$ to $[p-1-i-2r,p-1-i]$. A reflected start of zero would force $(2r)!\equiv1\bmod p$, which is impossible in this range. If $K=2n$ and $p>(H+2K+2)^{K^2}$, the translated resultant for any two distinct collision intervals of these lengths forces an open gap of more than $H$ between them. At most one interval of a given length can meet the midpoint. Reflection pairs the intervals strictly to its left and right. The total $2r$ is even, so none crosses the midpoint and exactly $r$ lie on each side. [Modular roots](Erdos478SplitCollisionStarts.lean) · [Wilson reflection](Erdos478WilsonCollisionStarts.lean) · [Separation](Erdos478PrimeSeparatedHalves.lean) · [Parity count](Erdos478SeparatedMirrorHalves.lean)

Each half therefore contains $n(n+1)/2$ disjoint pairs of equal factorials. A set of diameter at most $H$ can touch at most one of those pairs. Discard the pairs touched by any deletion, then remove one upper endpoint from each surviving pair without changing the image. This proves $D_p(S)+|\mathcal W|\ge n(n+1)/2$. The cost of one per deletion refers to these certified pairs. Other repeated values in the half can disappear together. [Finite-set erasures](Erdos478DeficitAfterWindowErasures.lean) · [Spaced pairs](Erdos478SpacedPairWindows.lean) · [Sum over lengths](Erdos478HalfPairAssembly.lean)

At $p=5$ the only gap-two collision is $[1,3]$. It crosses the midpoint, and both open halves have deficit zero. Here the gap polynomial has a double root. At $p=1409$ the gaps $2,4,6$ give six pairs in each half. The smallest upper-to-next-lower endpoint distance is $11$. An interval of diameter ten can therefore destroy at most one certified pair. Enumerating its starts from $0$ to $1408$ gives whole-half deficits of $138$ on each side and a minimum surviving deficit of $129$ on each side.

## Prime count and scope

Write $Q=n(n+1)$ and fix a positive integer $d$. The earlier reflected-orbit bound supplies more than $2^{2^{\lfloor Q/d\rfloor}}$ complete witnesses through the cutoff. For $n\ge8d$ put $b=\lfloor Q/(8d)\rfloor$ and $H=2^{2^b}$. Every witness larger than $2^{2^{4b}}$ meets the finite size condition. Even after discarding every integer at or below that threshold there are more than $H$ witnesses. Choosing an integer $d>8\log 2/\varepsilon$ and applying the earlier count inversion gives the stated lower bound on $H$ with $\gamma=1/(32d)$. The earlier deficit estimate concerned the full interval. The earlier separation theorem supplied polynomially many primes for a **fixed** length cutoff. Here the length cutoff grows with $X$. [Size estimates](Erdos478HalfWindowScale.lean) · [Surviving prime count](Erdos478ManyHalfWitnesses.lean) · [Earlier full-interval estimate](ReflectedOrbitFactorialDeficit.md) · [Earlier separation theorem](SeparatedFactorialCollisions.md)

Banks, Luca, Shparlinski and Stichtenoth bounded the number of missing factorial residues on infinitely many primes. Klurman and Munsch studied the mean over primes. Cobeli and Zaharescu also examined factorial frequencies in the first half numerically. The host conjecture asks for the limit of the full image size divided by $p$ over all primes and remains open. The DeepMind tracker, statement PR, Left to Solve entry and OMA reductions concern that limit. [Banks et al.](https://journals.tubitak.gov.tr/math/vol29/iss2/6/) · [Klurman and Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Cobeli and Zaharescu, Figure 2](https://arxiv.org/pdf/2011.07582) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [DeepMind tracker](https://github.com/google-deepmind/formal-conjectures/issues/750) · [DeepMind statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/73139)

## Verification

Lean 4.33.1 rebuilt the 79 notebook modules from source. Each object then passed a separate kernel replay. The declaration audit covers all 26 new declarations in the 11 modules, three earlier inputs and seven comparison fixtures. The fixtures expand the two half domains, the surviving factorial image, the deletion quantifiers and the pinned full-interval conjecture. Each new declaration depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. [Notebook replay command](../../README.md#replay)
