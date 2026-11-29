# Factorial images on all reduced rational windows

Let $p$ be prime. For each reduced fraction $0<m/q<1$ with $q<p$, put $s=\lfloor mp/q\rfloor$. The window with initial cutoff $L$, span $h$ and multiplier $c$ consists of the values $c(s+i)!\bmod p$ for $L\le i\le h$. Its indices must satisfy $s+h<p$. Denominators can have arbitrary prime factors and valuations. [Rational starts](Erdos478AllFareyAnchors.lean) · [window definition](Erdos478OrderedFactorialMatches.lean)

## Pair and family bounds

Fix $\alpha,\beta\ge0$ with $e=4\alpha+5\beta<1$, and set $Q=\lfloor p^\alpha\rfloor$, $H=\lfloor p^\beta\rfloor$. A single set of primes of ordinary relative density one works simultaneously for every pair of windows with denominators at most $Q$ and spans at most $H$. The two anchors must differ or their multipliers must differ. The first multiplier is nonzero. If $e>0$, the number of excluded primes through each integer $X\ge2$ is at most $(1+54/e)X^e+1$. [Exceptional primes](Erdos478FullFareyDensity.lean) · [intersection theorem](Erdos478UniversalWindowOverlap.lean)

| Pair of windows | Maximum allowed intersection |
| --- | ---: |
| Arbitrary denominators and initial cutoffs | 3 |
| Denominators share a prime, or either window omits index offset zero | 2 |
| Coprime denominators and both windows omit offset zero | 1 |

The bound of two is sharp for every prime $p>2^{40}$. Use the anchors $1/2$ and $(p\bmod4)/4$, starts $s_2,s_4$, and span four. The multipliers $(s_4+3)!$ and $(s_2+1)!$ align offsets $(1,3)$. Their quotient identity $(1+1/2)(2+1/2)=3+3/4=15/4$ aligns offsets $(3,4)$ as well. The two residues are distinct, and the theorem supplies the matching upper bound even when the initial entries are restored. The cutoff is sufficient. Sharpness of three for the unrestricted full windows remains open here. [Explicit construction](Erdos478SharpMixedAnchors.lean) · [unconditional prime threshold](Erdos478CompleteRationalWindowImages.lean)

For $M$ distinct anchors with arbitrary nonzero multipliers and common span $h\le H$, let $D$ denote the number of values in their union. Then $M(h+1)\le D+3\binom M2$ and $Mh\le D+2\binom M2$. Each single window is injective on its offsets. The second inequality applies the pair estimate after deleting offset zero from each window. [Window sizes and family inequalities](Erdos478MixedAnchorUnion.lean)

## The complete Farey family

Take **all** reduced fractions with $2\le q\le Q$, and use the original factorials with multiplier one. For $p\ge5$ the index intervals of span $H$ are disjoint. Distinct reduced fractions differ by at least $1/Q^2$, and the exponent condition ensures $Q^2(H+1)\le p$. Their union $I$ lies in $[1,p)$ and has exactly $(H+1)\sum_{q=2}^Q\varphi(q)$ elements. On the same prime set, if $2\alpha<\beta$ then

\[
  |I|-|\{i!\bmod p:i\in I\}|\ \le\ |I|\,p^{2\alpha-\beta}.
\]

Thus the missing share tends to zero whenever $I$ is nonempty. For $\alpha=1/20$, $\beta=3/20$ the share is at most $p^{-1/20}$ outside at most $(1+1080/19)X^{19/20}+1$ primes through $X$. The multiplicative inequality also covers the empty family. Erdős 478 asks for the image proportion on **all** indices $1\le i<p$ along **all** primes. That limit remains open. [Farey count](Erdos478AllFareyAnchors.lean) · [index disjointness](Erdos478DisjointFareyWindows.lean) · [complete_farey_law](Erdos478CompleteRationalWindowImages.lean) · [pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Why the bounds survive mixed denominators

At a start $s=\lfloor mp/q\rfloor$, consecutive factorial quotients lift to rising products with phase $x=(q-(mp\bmod q))/q$. At a good prime, equality between modular quotients implies equality between their rational values. Two increasing matches of gaps $u,v$ then force $q^u=r^v$ by equality of the reduced denominators. If three matches increase on both sides, their gap pairs are multiples of a common primitive stride $(a,b)$. Equal strides force the same phase and alignment. For $a>b>0$, write $(z)_j=\prod_{i=0}^{j-1}(z+i)$. Once the chunk ratio $(X+na)_a/(Y+nb)_b$ reaches one, it is strictly greater than one at every later chunk. A product balance at a positive number of chunks can therefore occur only once. Interchanging the sides covers $b>a$. [Denominators and strides](Erdos478CommensurateRisingProducts.lean) · [ratio crossing](Erdos478RisingRatioCrossing.lean) · [balance uniqueness](Erdos478RisingBalanceUniqueness.lean) · [three increasing matches](Erdos478RisingMatchTriples.lean)

A common denominator prime prevents reversal of order by coprimality of the reduced numerators. Coprime denominators force reversal, but the rational prefix values on either side strictly increase from offset one. Any reverse pair must therefore use offset zero on at least one side. These constraints yield the three bounds in the table. [Orientation proof](Erdos478RationalMatchOrientations.lean) · [cardinality argument](Erdos478MixedDenominatorMatchBounds.lean)

## Scope and verification

Earlier notebook results give overlap at most one, or a weighted error for larger spans, within one fixed positive denominator-valuation class. The construction above treats all denominator classes together. Grebennikov, Sagdeev, Semchankau and Vasilevskii study distinct factorial residues modulo primes. Bourgain, Garaev, Konyagin and Shparlinski study related multiplicative congruences in short intervals. Live DeepMind and Open Math Agents searches found no matching all-denominator theorem. Historical priority is unestablished. [Exact fixed-class bound](https://github.com/vincentkoc/solved-conjectures/pull/522) · [weighted fixed-class bound](https://github.com/vincentkoc/solved-conjectures/pull/534) · [factorial residues](https://doi.org/10.4171/rmi/1422) · [multiplicative congruences](https://arxiv.org/abs/1210.6429) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478)

Direct enumeration at $p=1{,}000{,}003$, $Q=10$ and $H=4$ gives 31 disjoint intervals and 155 distinct unscaled factorial residues on their 155 indices. All 1,895 distinct normalized rational quotient values remain distinct modulo this prime. The two scaled windows at denominators two and four have exactly the common residues 62,694 and 735,104 with or without offset zero. This finite check uses fixed cutoffs independently of the power-law example.

Sixteen new modules passed strict Lean 4.33.1 compilation twice with byte-identical objects. The independent exact-name kernel replay covered the full 41-module notebook closure. All 97 audited public declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The audit checked the pinned conjecture signature and 21 further hypotheses or edge cases. From the pinned Lake environment run the [notebook replay script](../../../scripts/replay-research) with entry module `Erdos478CompleteRationalWindowImages`.
