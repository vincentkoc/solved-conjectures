# Separated holes in a critical cyclic covering template

Let \(p\to\infty\) through positive cyclic orders, \(k=\lfloor\sqrt p\rfloor\), and \(A\) be uniform among the \(k\)-element subsets of \(\mathbb Z/p\mathbb Z\). For each order fix a template \(T\subseteq I_m=\{0,\ldots,m-1\}\). Suppose \(|m/k-\log k|\le C\) eventually. The probability of \(A+T=\mathbb Z/p\mathbb Z\) stays bounded away from zero if and only if, eventually, every \(k\)-separated subset of the missing offsets \(I_m\setminus T\) has bounded cardinality. The separation is ordinary integer separation in the displayed interval. Both bounds are uniform along the sequence. The template, the interval length and the number of holes can all vary with the order. [Equivalence](Green39PackedTemplateEquivalence.lean).

## Finite upper estimate

Choose \(h\ge1\) missing offsets \(b_0<\cdots<b_{h-1}<m\) with successive gaps at least \(s\), and suppose \(m<p,\ 2m\le p-k,\ 2\le k\le p\). When \(s\le m\), put \(F(v)=\binom{p-1-v}{k-1}/\binom{p-1}{k-1}\) for the offsets below. Then
\[
 \Pr[A+T=\mathbb Z/p\mathbb Z]\le
 \bigl(1-hF(m-1)+(h-1)F(m-1+s)\bigr)^{\lfloor k/2\rfloor}.
\]
If \(m/k-\log k\to c\), \(s/k\to a>0\), every \(r<e^{-c}(1-e^{-a})/2\) gives an eventual bound \(\exp(-rh)\) for such packings. In particular the cover probability tends to zero when their sizes diverge. [Uniform cyclic slice](Green39PackingRootedTransfer.lean) · [Finite and limiting rates](Green39SeparatedHolePacking.lean).

Under the rooted uniform spacing law, a pair \(x,y\) of consecutive empty-site counts obstructs coverage when \(x\ge m-1-b_i,\ y\ge b_i\) for any deleted \(b_i\). The new rectangle for \(b_i\) intersects the preceding union in exactly its intersection with the rectangle for \(b_{i-1}\). This gives the exact union count with one term for each consecutive deleted-offset gap. Negative association bounds the joint avoidance probability over \(\lfloor k/2\rfloor\) disjoint pairs. The proof specializes the conditional-sum method for negative association. Adding one unit to coordinate \(i\) with weight \(x_i+1\) transports the uniform weak-composition law to the next layer. Conditional on the mass in a block, its two complementary blocks factor. Their increasing conditional expectations vary in opposite directions. [Rectangle identity](Green39PackingRectangleUnion.lean) · [Block dependence](Green39DisjointGapAssociation.lean) · [Efron](https://doi.org/10.1214/aoms/1177700288) · [Joag-Dev and Proschan](https://doi.org/10.1214/aos/1176346079).

## Converse

A maximal \(k\)-separated packing of at most \(H\) holes covers all holes by at most \(H\) integer intervals of radius \(k-1\). Removing these intervals leaves an inner template \(U\subseteq T\) with \(m\le |U|+2kH\) and at most \(H+1\) sites \(u\in U\) with \(u+1\notin U\). For independent centres of inclusion probability \(s\), with \(q=1-s\), a vacancy in any fixed block of \(\ell\) consecutive outputs has probability at most \(q^{|U|}(1+\ell s|\{u\in U:u+1\notin U\}|)\). The first vacant output is either at the start or follows a covered output witnessed at an exit. Positive association multiplies lower bounds for whole blocks. A binomial second-moment estimate transfers the result to the exact sample size. For \(m/k\ge\log k-C\) and bounded packing \(H\), the proof gives the explicit eventual lower bound \(\tfrac12\exp[-4(H+2)\exp(C+2H+1)]\). [Trimming](Green39TrimmedHoleComponents.lean) · [First vacancy](Green39CoveredBlockEntrance.lean) · [Fixed-size lower bound](Green39BlockCoverTransfer.lean) · [Uniform positivity](Green39BoundedPackingPositive.lean).

The pinned Green 39 predicate allows an adaptive translate cover with budget \(100k\). A fixed template certifies that event when it fits the budget and covers. The critical interval here has length of order \(k\log k\); the criterion concerns fixed templates. The single-deletion result determines the exact limiting probability for one hole at any normalized depth. The present criterion tests positivity for an unrestricted pattern of holes. [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [Single-deletion profile](Green39CyclicDepthWindow.lean).

The finite enumeration checked the add-one weights in 8,001 cases and tested the multi-hole count on 5,543 templates, 130,801 spacing profiles and 12,856 disjoint-pair counts.

## Verification

Lean 4.33.1 compiled and independently kernel-replayed all 16 new modules and the published Harris input. Their named axiom reports covered 104 new declarations and 2 in the Harris module. Five earlier objects received fresh kernel replays and 8 reports. Dependency-closed receipts qualified 135 further modules and 462 reports. Development and independent objects agreed on all 105 named checks in the pinned-source comparison. The audit verified 282 pinned upstream sources and 1,405 object components. Named declarations used only axioms among `propext`, `Classical.choice` and `Quot.sound`.
