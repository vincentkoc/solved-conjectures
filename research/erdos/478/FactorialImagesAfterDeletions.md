# Factorial images after arbitrary deletions

Write \(a_p(J)=|\{i!\bmod p:i\in J\}|\) and \(t=|[1,p)\setminus J|\). For fixed \(c,\delta\ge0\) with \(12c^2+120\delta<25\), **every sufficiently large prime** satisfies
\[
  t\le\delta p\quad\Longrightarrow\quad a_p(J)\ge c\sqrt p
  \qquad\text{for every }J\subseteq[1,p).
\]
For example, the coefficient \(5/4\) survives deletion of any \(p/20\) indices. After any \(o(p)\) deletions one retains every fixed coefficient below \(5/\sqrt{12}\). Equivalently, for any set of fewer than \(c\sqrt p\) residues, more than \(\delta p\) positive indices have their factorial outside the set. This counts indices with multiplicity. The finite inequality for odd primes is \(25p\le12a_p(J)^2+85+10D_p+120t\), with the previously checked reciprocal-parity discrepancy \(D_p=o(p)\). [Deletion and escape theorems](Erdos478RobustFactorialImages.lean) · [discrepancy](Erdos478ParityProductValueBounds.lean) · [whole-image predecessor](JointSignedProductBounds.md)

## Which transitions survive

Include index zero precisely when \(1\in J\), since \(0!=1!\). Intersect the resulting set with its reflection about \((p-1)/2\), obtaining \(C\). A nonzero class \(x\) gives a usable edge when both \(x.\mathrm{val}\) and \(x.\mathrm{val}-1\) belong to \(C\). Each omitted positive index destroys at most two edges before reflection. Reflecting can at most double the loss, so at most \(4t\) edges disappear. At \(p=5\), deleting just index 3 destroys all four. [Positive-index count](Erdos478PositiveIndexLoss.lean) · [reflected factorials](Erdos478RetainedFactorialEdges.lean)

Let \(E,O\) be the even- and odd-index factorial images on \(C\), \(P=EO\) and \(S=P\cup(-P)\). On a usable edge, Wilson reflection supplies \(x\in P\) for even representative and \(x^{-1}\in P\) for odd representative. The reflected edge supplies the opposite sign when needed, placing both \(x\) and \(x^{-1}\) in \(S\). Each lost edge removes at most one value from the mixed-product witness image. Applying the earlier joint product inequality to these two counts gives the finite deletion theorem. [Signed and inverse coverage](Erdos478SignedRetainedEdges.lean) · [capacity after edge loss](Erdos478RetainedProductCapacity.lean)

## The two end windows

For every odd prime and every \(H\ge1\) with \(H^2+1<p\), take \(J=[1,H]\cup[p-1-H,p-1]\). Then \(a_p(J)^2\ge7(H-1)\). For each \(2\le x\le H\), the four elements \(x,-x,x^{-1},-x^{-1}\) lie in \(S\setminus\{1,-1\}\). Distinct \(x\)'s give disjoint four-element sets because \(4\le xy\le H^2<p-1\). The signed-product bound below converts this count to the stated factorial-image estimate. The earlier two-ended result gives larger images on a density-one set of primes. [Every-prime bound on the actual positive indices](Erdos478SeparatedEndTransitions.lean) · [earlier density estimates](TwoEndedFactorialImages.md)

## The weighted product inequality

In any finite field, suppose \(E\) is stable under \(x\mapsto-1/x\), \(O\) under \(x\mapsto1/x\), and negation fixes no element of \(E\cup O\). Put \(a=|E\cup O|\), \(P_0=EO\setminus\{1,-1\}\) and \(S_0=(EO\cup(-EO))\setminus\{1,-1\}\). For every real \(w\ge0\),
\[
 w|P_0|+|S_0|\le a^2
 \begin{cases}
 (w+2)(w+4)/(3w+14), & 0\le w\le2,\\
 (3w+2)(w+1)/(4(2w+1)), & w\ge2.
 \end{cases}
\]
The same four orbit populations bound both cardinalities. Two polynomial identities certify the displayed coefficients. At \(w=0\) this gives \(7|S|\le4a^2+14\). At \(w=2\) it recovers the earlier joint bound. Finite-field sharpness is established here for the signed endpoint. Sharpness at intermediate weights is open in this note. [Weight inequalities](Erdos478WeightedProductSupport.lean) · [polynomial identities](Erdos478WeightedProductQuadratics.lean) · [signed bound](Erdos478SignedProductOptimum.lean)

The rational configuration \(E=\{2,-1/2,5,-1/5\}\), \(O=\{3,1/3,5,1/5\}\) has a seven-element union, 16 mixed products and 30 signed products. With common denominator 30, its modular reduction has these cardinalities and reflection laws at every prime outside an explicit set of 28 primes. The largest exception is 313. Lean checks both directions for this configuration using numerator differences and checks the example directly at 67. [Exact exceptional set](Erdos478SevenPointProductModel.lean) · [finite-field example](Erdos478SignedProductOptimum.lean)

## Scope and verification

The pinned question asks whether \(a_p([1,p))/p\to1-1/e\) along the primes. Its limit remains open. Grebennikov, Sagdeev, Semchankau and Vasilevskii study products and quotients of factorials on the full interval and shorter intervals. Hu gives the stronger full-image exponent \(8/15\) using three consecutive factorials and an incidence theorem. Deleting \(t\) indices destroys at most \(3t\) consecutive triples, so the same source of incidences still has positive density for any fixed deletion share below \(1/3\). The checked contribution here gives explicit finite constants from reflected pairs and the exact weighted and signed statements above. Historical priority for those statements is unestablished. [Pinned question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Grebennikov et al.](https://doi.org/10.4171/RMI/1422) · [Hu](https://arxiv.org/abs/2608.01781)

The DeepMind issue and PR concern the statement. Left to Solve lists the question as research-open. Searches of Open Math Agents for the exact declaration and for signed products and deletions found no matching result. An independent enumeration checked all 18,632 admissible ordered pairs of reflected nonzero sets for odd primes through 13 against the inequalities for all real weights, all 70,740 retained index sets for odd primes through 17, and all 8,330 eligible prime-depth pairs through 2,000. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Lean 4.33.1 produced byte-identical objects in two builds of the 11 new files. The clean build checked 25 earlier dependency objects against their source and object hashes. Independent exact-name kernel replay passed for all 36 notebook modules and the two pinned host modules. The separate audit checked all 56 public declarations and six imported results. Each uses only subsets of `propext`, `Classical.choice` and `Quot.sound`. Seven parameter and boundary examples and a direct type check cover the positive domain and the prime filter of the pinned conjecture. From its Lake environment, run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478RobustFactorialImages Erdos478SevenPointProductModel`. [Replay script](../../../scripts/replay-research)
