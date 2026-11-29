# Shannon entropy of factorial residues

Let \(p\) be prime and choose \(n\) uniformly from \(1,\ldots,p-1\). Write \(q_r=\Pr(n!\bmod p=r)\) and \(H_p=\sum_{q_r>0}q_r\log(1/q_r)\), with natural logarithms. For every real \(\beta<6/11\), all sufficiently large primes satisfy \(H_p>\beta\log p\). More precisely,
\[
  \frac{\exp H_p}{p^\beta}\longrightarrow\infty,\qquad
  \exp H_p\leq |\{n!\bmod p:1\le n<p\}|.
\]
The entropy counts multiplicities. At \(p=101\), for example, the image has 64 elements and the effective support \(\exp H_p\) is approximately \(57.68\). [Prime-filter estimate](Erdos478EntropyExponent.lean.in) · [Effective support](Erdos478FactorialEffectiveSupport.lean.in)

The finite estimate applies to **every** interval \(I=[b,b+h)\) with \(b\ge0\), \(h\ge3\) and \(b+h\le p\). Define \(H_I\) with a uniform index from \(I\). Put \(N=h-2\) and \(L=1+\lfloor\log_2 h\rfloor\). Then
\[
  11h H_I\ \ge\ N\bigl(6\log N-18\log L-\log 1331-11\log 2\bigr).
\]
Given \(\beta<6/11\), one threshold in \(h\) gives \(H_I>\beta\log(h+1)\) for every eligible prime and start. For the host sample take \(b=1\), \(h=p-1\), giving \(N=p-3\). DeepMind asks for the fraction of distinct residues to approach \(1-e^{-1}\) over all primes. The entropy estimate gives a sublinear lower bound on that image and leaves its limiting fraction open. [Canonical and interval estimates](Erdos478CanonicalFactorialEntropy.lean.in) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Three consecutive factorials

For any \(A,B,C\subseteq\mathbb F_p\) of sizes \(a,b,c\), let \(t\) count any set of starts \(n\ge0\), \(n+2<p\), with \(n!\in A\), \((n+1)!\in B\) and \((n+2)!\in C\) in the field. The bound
\[
 t^6\le1331\,a^3 b^4 c^4
\]
allows the three alphabets to have very different sizes. The case \(A=B=C\) was the basis of the earlier image-size estimate. [Three-alphabet theorem](Erdos478FactorialBoxCounts.lean.in) · [Earlier image-size proof](FactorialIncidenceExponent.md)

Hu's transition \(T_u(x)=u+u^2/x\) sends the first factorial to the third when \(u\) is the middle factorial. Cauchy–Schwarz on the first coordinate and Hu's multiplicity-two estimate give \(t^2\le a(bc+2I)\). Here \(I\) counts incidences between \(C\times C\) and at most \(b^2\) distinct lines arising from pairs of middle parameters. If \((bc)^2\le p^3\), Lewko bounds \(I\) by \(3(bc)^{4/3}+b^2+c^2\). For \(b\le c^2\) and \(c\le b^2\), both square terms are at most \((bc)^{4/3}\). This gives \(t^2\le11a(bc)^{4/3}\). Above the incidence range \(t\le p\) suffices. [Mixed moment](Erdos478MixedResponseMoment.lean) · [Line count](Erdos478MixedTransitionLines.lean.in) · [Incidence bound](Erdos478MixedAlphabetIncidences.lean.in) · [Hu](https://arxiv.org/abs/2608.01781) · [Lewko](https://arxiv.org/abs/2609.27023v3)

For the unbalanced cases, either adjacent pair determines the start, so \(t\le ab\) and \(t\le bc\). The two outer factorials determine \((n+1)(n+2)\) because the first factorial is nonzero. Equality for two starts \(i,j\) gives \((i-j)(i+j+3)=0\), hence \(t\le2ac\). Multiplying the appropriate cubed pair bounds gives the claimed exponents. At \(p=2\) there are no eligible starts. [Endpoint fibres](Erdos478FactorialEndpointFibres.lean.in) · [Unbalanced arithmetic](Erdos478ThreeAlphabetArithmetic.lean)

## From counts to entropy

Group residues by the dyadic bin of their frequency in \(I\). For a residue occurring \(f\) times, its bin contains at most \(2h/f\) distinct residues. Put each start \(n\) into the cell given by the three bins at \(n,n+1,n+2\). There are at most \(L^3\) cells. If \(t_n\) is the size of the cell containing \(n\), the entropy bound for the cell label gives
\[
 \sum_n \log t_n\ge N(\log N-3\log L).
\]
Apply the three-alphabet bound to each occupied cell and take logarithms. For each offset \(j=0,1,2\), the shifted starts are distinct members of \(I\). Their sum of information values \(\log(h/f_{(n+j)!})\) is at most \(hH_I\). The three weights sum to \(3+4+4=11\), giving the finite estimate. [Bin capacity](Erdos478FrequencyBinCapacity.lean) · [Average log cell size](Erdos478LogCellSize.lean) · [Weighted cell bound](Erdos478FactorialCellMass.lean.in) · [Aggregation](Erdos478FactorialEntropyFromTriples.lean.in)

## Scope and replay

Hu proved the \(8/15\) image bound and supplied the factorial transition identities and multiplicity argument. Lewko proved the subcritical incidence theorem. The earlier notebook proof combined these results for support size. The present estimate also controls the frequency distribution. Historical priority for the entropy consequence is unestablished. The live records checked on 29 November 2026 concern the canonical statement, a conditional reduction and a complement bridge. [Hu's proof source](https://github.com/hxypqr/factorial-residues-mod-prime/tree/48bd9059408858b01097e3cf43774193d3151298) · [Lewko's proof source](https://github.com/mrklwk/szemeredi-trotter-lean/tree/844228bc6c042e59373888d1b69f4e215d1c00e4) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Complement bridge](https://github.com/lefttosolve2/open-math-agents/pull/73610)

From the pinned Formal Conjectures checkout, set the shell variable NOTEBOOK to the notebook checkout and run the command below. The optional archive paths and compatibility edits are documented with the original incidence replay. [Pinned revisions and replay](replay-transition-incidences)

~~~sh
lake env python3 "$NOTEBOOK/research/erdos/478/replay-transition-incidences" --with-entropy
~~~

Independent integer enumeration checked 253,449 triples of nonempty nonzero alphabets over the fields of orders 3, 5 and 7. The finite entropy inequality, after exponentiation to integer products, passed on 4,909 intervals, including every eligible interval through prime 47. The cell inequality passed for their 25,803 occupied frequency cells.

All 50 proof objects reproduced byte-for-byte in an independent build from the pinned sources. Each passed exact-name kernel replay, as did the separately rebuilt host module. Both builds checked 14 examples and the axioms of all 62 new public declarations and eight dependencies. One declaration was axiom-free. The others used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The separate audit of the open host statement reports its existing `sorryAx`.
