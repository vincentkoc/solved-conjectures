# Mixed factorial products and their negatives

For an odd prime $p$, write $a_p$ for the size of the image of $1!,\dots,(p-1)!$ modulo $p$. The Lean proof gives two unconditional bounds.
\[
35p\le18a_p^2+115,\qquad
a_p\ge c\sqrt p\quad\text{eventually along the primes for every }0\le c<5/\sqrt{12}.
\]
The second coefficient is about $1.44338$. It increases the [previous checked coefficient](SignedInversionProducts.md) of $\sqrt2$. The proof uses the existing reciprocal-parity discrepancy estimate. The [pinned Erdős question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) asks for a positive limit of $a_p/p$, namely $1-1/e$. [Finite inequality and prime-filter theorem](Erdos478FactorialSignedCoverage.lean)

## The joint counting inequality

Let $E$ and $O$ be finite-field sets stable under $x\mapsto-1/x$ and $x\mapsto1/x$, respectively. Assume $x\ne-x$ on their union. Write $a=|E\cup O|$, $P=EO$ and $S=P\cup(-P)$. Then
\[
5(2|P|+|S|)\le6a^2+30.
\]
For factorials, take the even and odd indices in $[0,p)$. Wilson reflection gives the two stability conditions, and $0!=1!$ makes $a=a_p$. Every nonzero residue with even representative belongs to $P$. Its negative has odd representative, so $S$ is the entire multiplicative group. The earlier reciprocal-parity calculation gives $4p\le6|P|+2$ and $3(p-1)\le4|P|+2D_p$, where $D_p=o(p)$. Combining these estimates gives the pointwise bound above and the finite inequality $25p\le12a_p^2+85+10D_p$. [Sign coverage](Erdos478FactorialSignedCoverage.lean) · [reciprocal counts](Erdos478MixedProductCoverage.lean) · [error estimate](Erdos478ParityProductValueBounds.lean)

The new count records which mixed products remain distinct after negation. Indeed, $S=(E\cup(-E))(O\cup(-O))$, and both enlarged sets retain their reflection laws. For each field element inspect the labelled slots $x,-x,1/x,-1/x$. Let $e,o$ count anchors with two occupied slots of even or odd type alone. Let $m,f$ count anchors with three or four occupied slots. An anchor is counted as a field element, including when two labelled slots coincide. The mass identity is $2e+2o+3m+4f=4a$. [Closing the two sets under negation](Erdos478SignClosedProducts.lean) · [slot definitions](Erdos478SignedInversionSlots.lean)

The signed product count gives 32 certificates for each product outside $\{1,-1\}$. Apply it also to the enlarged sets. For the enlarged count an anchor pair contributes at most eight labels. It contributes zero if an anchor is empty or if both anchors have the same pure type. The table gives the resulting combined capacity for two copies of the original count and one enlarged count. [Certificate fibres](Erdos478SignedProductDecoder.lean) · [finite table and quadratic identity](Erdos478WeightedSignedSlots.lean)

| Anchor types | Even only | Odd only | Three slots | Four slots |
| --- | ---: | ---: | ---: | ---: |
| Even only | 0 | 16 | 16 | 24 |
| Odd only | 16 | 0 | 16 | 24 |
| Three slots | 16 | 16 | 20 | 24 |
| Four slots | 24 | 24 | 24 | 24 |

Write $P_0=P\setminus\{1,-1\}$ and $S_0=S\setminus\{1,-1\}$. Summing the table and completing squares gives
\[
160(2|P_0|+|S_0|)+8(e+o-m-3f)^2+40(e-o)^2\le192a^2.
\]
Restoring the two neutral signs adds at most six to $2|P_0|+|S_0|$. Equality in the nonneutral estimate requires $e=o$ and $e+o=m+3f$. [Joint stability and cardinality bound](Erdos478SimultaneousProductBounds.lean)

## Sharpness under reflection

In $\mathbb F_{2003}$ a checked example has $a=20$, $|P|=150$ and $|S|=186$. Both sides of the joint bound equal 2430. The same cardinalities occur in every prime field with $p>67\,928\,637\,961\,384\,200$. For that family take the rational pairs $\{u,-1/u\}$ for $u=2,3,5$ in $E$, and $\{u,1/u\}$ for $u=7,11,13$ in $O$. Put all four signs and inverses for $u=17,19$ in both sets. Clearing the common denominator $9\,699\,690$ gives an integer model. Reduction preserves the original, product and signed-product cardinalities once the modulus exceeds twice the largest absolute product numerator. These examples concern arbitrary reflected sets. [Small prime-field witness](Erdos478JointProductExtremizer.lean) · [reduction lemmas](Erdos478ReductionOfSignedProducts.lean) · [every sufficiently large prime](Erdos478SharpJointPrimeFields.lean)

The coefficient $6/5$ in $2|P|+|S|\le(6/5)a^2+6$ is also asymptotically sharp for arbitrary reflected sets. The following count for growing $a$ is on paper. For each $k\ge1$ use $3k$ distinct positive prime bases of each pure type and $2k$ further prime bases of full type. Unique factorization distinguishes products from different unordered pairs of bases by their unsigned exponent vectors. A pure even base paired with a pure odd base supplies four products and eight signed products, totalling $36k^2$ and $72k^2$. Full and pure bases supply $96k^2$ products with both signs already included. Two distinct full bases give eight products per unordered pair, and one full base gives four nonneutral squares. Together with the two neutral products this contributes $16k^2+2$ to each count. Thus $a=20k$, $|P|=148k^2+2$ and $|S|=184k^2+2$. For each fixed $k$ all but finitely many primes preserve these cardinalities and reflection laws by reduction of the finitely many distinct rational numbers.

## Comparison and replay

Chen and Dai use Wilson reflection and inverse parity to count two-factorial products. Grebennikov, Sagdeev, Semchankau and Vasilevskii obtained the historical $\sqrt2$ coefficient from near-complete product coverage. In their Section 5, the starts and the prime gaps used are odd, so their displayed products have one even and one odd factorial index. Their coverage estimate combined with the earlier $8|P|\le3a_p^2+16$ would give the coefficient $\sqrt{8/3}$ on paper. The Lean proof here uses the independently checked inverse-parity estimate. Hu’s stronger $a_p\gg p^{8/15}$ uses a Cartesian incidence theorem. Historical priority for the joint finite inequality is unestablished. [Chen and Dai](https://math.colgate.edu/~integers/g21/g21.pdf) · [Grebennikov et al., Section 5](https://ems.press/content/serial-article-files/47109) · [Hu](https://arxiv.org/abs/2608.01781) · [previous finite inequality](https://github.com/vincentkoc/solved-conjectures/pull/598)

Live checks covered the [DeepMind problem file](https://github.com/google-deepmind/formal-conjectures/pull/4078), [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478), [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=Erdos478) and the personal notebook. Run the notebook replay from the pinned Formal Conjectures checkout.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478FactorialSignedCoverage Erdos478SharpJointPrimeFields
~~~

Lean 4.33.1 rebuilt all 27 notebook modules in a fresh source and object tree. Each object matched its development or previously verified hash. Exact-name kernel replay covered all 27 modules and two pinned host modules. The axiom audit checked 28 new public declarations and five imported results, each using only a subset of `propext`, `Classical.choice` and `Quot.sound`. Nine direct checks covered the host image and prime filter, small-prime boundaries, the coefficient improvement and equality. Independent enumeration checked the stability inequality on 18,632 reflection-stable pairs of subsets at primes 3, 5, 7, 11 and 13, and checked the factorial inequalities at every odd prime below 1000.
