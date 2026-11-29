# Mixed factorial products under signed inversion

For an odd prime $p$, let $E$ and $O$ be the residues of the even and odd factorials with indices in $[0,p)$. Write $a=|E\cup O|$ and $P=|EO|$. Wilson reflection gives $x\in E\Rightarrow -1/x\in E$ and $y\in O\Rightarrow 1/y\in O$. Since $0!=1!$, $a$ is exactly the cardinality in the pinned positive-index question. [Reflection and the host image](Erdos478ReflectedParityValues.lean) · [pinned Erdős 478](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

**The finite bound is $8P\le 3a^2+16$.** More generally, it holds for any pair of subsets of a finite field with the two reflection symmetries above and $x\ne -x$ for all $x\in E\cup O$. Deleting $\{1,-1\}$ gives $8|EO\setminus\{1,-1\}|\le3a^2$. The previous notebook bound was $16P\le7a^2+8a$. [Finite-field theorem with stability](Erdos478ReflectedProductStability.lean) · [earlier mixed-product estimate](MixedParityProducts.md)

## How the factor of 32 arises

At an anchor $u$, inspect the four labelled values $u,-u,u^{-1},-u^{-1}$, retaining repeated values in distinct slots. Let $e,o,m,f$ count anchors of the following four types. Two occupied slots can belong only to the even set or only to the odd set, giving the first two types. Three or four occupied slots give the last two. Empty anchors contribute zero. Every slot transform permutes the field, so $2e+2o+3m+4f=4a$. For an ordered pair of anchors, a label records the two inversion bits and the product sign. The entries below are upper bounds for the number of mixed labels. One representative of each type attains every corresponding entry. [Slot count and finite table](Erdos478SignedInversionSlots.lean) · [anchor identity](Erdos478SignedInversionAnchors.lean)

| Occupied slots | Even only | Odd only | Three | Four |
| --- | ---: | ---: | ---: | ---: |
| Even only | 0 | 4 | 4 | 8 |
| Odd only | 4 | 0 | 4 | 8 |
| Three | 4 | 4 | 6 | 8 |
| Four | 8 | 8 | 8 | 8 |

Any witness $z=xy$ with $x\in E$, $y\in O$ gives 16 distinct certificates by changing the two anchor slots independently. For $y\ne\pm x$, exchanging the factors gives 16 more. For $y=\pm x$ and $z\ne\pm1$, use $x,y^{-1}$ instead. These 16 certificates now have raw product $w=x/y=\pm1$. The first anchor and its inversion bit recover the first factor up to sign, hence recover $x^2$. Decoding this certificate as $x^2w$ recovers $z$. The two sets are disjoint, and this single decoding rule works across all products. [Certificate injectivity](Erdos478SignedProductCertificates.lean) · [neutral decoder and 32-element fibres](Erdos478SignedProductDecoder.lean)

Summing the entries over ordered anchor pairs and completing squares gives the stronger inequality
\[
128|EO\setminus\{1,-1\}|+4(e+o-2f)^2+8(e-o)^2+3m^2+4m(e+o+2f)\le48a^2.
\]
In particular, equality in the bound for the nonneutral products forces $m=0$ and $e=o=f$. [Census](Erdos478SignedInversionCensus.lean) · [weighted inequality](Erdos478ReflectedProductStability.lean)

## Equality examples for the reflection hypotheses

Lean checks examples with $(p,a,P)=(67,8,26)$ and $(269,16,98)$. Both attain $8P=3a^2+16$. These are arbitrary reflected sets in the indicated prime fields. [Checked examples](Erdos478ReflectedProductExamples.lean)

There is also a direct construction for every $k\ge1$. The following argument for the whole family is on paper. Choose $3k$ distinct positive rational primes as bases and divide them into three sets of $k$. For a base $u$ of the first type put $u,-1/u$ in $E$. For one of the second type put $u,1/u$ in $O$. For the last type put all four values $\pm u,\pm1/u$ in both sets. Unique factorization separates the unsigned exponent vectors of products supported on different unordered pairs of bases. The first two types together give $4k^2$ products. Pairs involving one full and one pure base give $16k^2$. Pairs of different full bases give $8\binom{k}{2}$, and a single full base gives four nonneutral products. Adding the two neutral products gives $a=8k$ and $P=24k^2+2$. Reduction preserves these counts at every prime outside the finite set dividing a denominator or the numerator of a nonzero difference between listed values or products. Thus $3/8$ is the optimal leading coefficient for the abstract reflection hypotheses. Sharpness for actual factorial sets remains open.

## Consequences for factorials

The checked reciprocal-parity count gives $4p\le6P+2$ pointwise and $3(p-1)\le4P+2D(p)$ with $D(p)=o(p)$. Substitution gives
\[
16p\le9a^2+56,\qquad
6(p-1)\le3a^2+16+4D(p).
\]
Consequently $a\ge c\sqrt p$ eventually on the exact prime filter of Erdős 478 for every $0\le c<\sqrt2$. All three applications use the notebook's proved reciprocal discrepancy. The host asks for the limit of $a/p$ to equal $1-1/e$ and remains open. [Factorial specialization and prime filter](Erdos478FactorialSquareRootTwo.lean) · [coverage](Erdos478MixedProductCoverage.lean) · [relative discrepancy](Erdos478ParityProductValueBounds.lean)

Grebennikov, Sagdeev, Semchankau and Vasilevskii already proved the $\sqrt2$ coefficient by covering almost the whole field with unrestricted factorial products. Hu proves the stronger exponent $8/15$ using a Cartesian-product incidence theorem, and gives a generalization to other sequences. The finite reflected-set inequality and its stability term are the scope of this contribution. Historical priority for that inequality is unestablished. [GSSV, Theorem 1 and Corollary 1](https://arxiv.org/html/2204.01153#S1) · [Hu](https://arxiv.org/abs/2608.01781) · [Hu's generalization](https://arxiv.org/abs/2609.05652)

The duplicate check covered the host issue, associated changes, Left to Solve, Open Math Agents and prior notebook results. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents search](https://github.com/lefttosolve2/open-math-agents/issues?q=Erdos478) · [earlier notebook contribution](https://github.com/vincentkoc/solved-conjectures/pull/411)

With Lean 4.33.1 in the pinned Lake environment, pass the following two modules to the [notebook replay script](../../../scripts/replay-research).

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478FactorialSquareRootTwo Erdos478ReflectedProductExamples
~~~

Independent builds produced identical objects for all 21 notebook modules. Fresh kernel processes replayed those modules and the two pinned host modules. Seven checks compared signatures or examples with their intended statements. All 62 named declarations and projections audited used only subsets of `propext`, `Classical.choice` and `Quot.sound`. Independent enumeration verified the stability bound for all 18,632 reflected pairs in the fields of orders 3, 5, 7, 11 and 13.
