# Covering a cyclic group with a singly punctured interval

Let \(p\to\infty\) through any sequence of positive integers, \(k=\lfloor\sqrt p\rfloor\), and \(A\) be a uniform \(k\)-subset of \(\mathbb Z/p\mathbb Z\). Delete a prescribed site \(t\) from the interval \(I_m=\{0,\ldots,m-1\}\). Write \(d=\min(t,m-1-t)\). If \(0\le t<m\), \(m/k-\log k\to c\), and \(e^{-d/k}\to\beta\), then
\[
 \Pr[A+(I_m\setminus\{t\})=\mathbb Z/p\mathbb Z]\ \longrightarrow\
 \exp[-e^{-c}(2-\beta)].
\]
For \(d/k\to\alpha<\infty\), take \(\beta=e^{-\alpha}\). A deletion at the endpoint gives \(\exp(-e^{-c})\). A deletion with \(d/k\to\infty\) gives \(\exp(-2e^{-c})\). Both templates have \(m-1\) points. The centre set in the host declaration can depend on the sample and must meet a prescribed budget. A fixed covering template certifies that event whenever its cardinality is within budget. The critical template size here grows like \(k\log k\), whereas the literal Green 39 budget is \(100k\). [Window theorem](Green39CyclicDepthWindow.lean) · [Endpoint, interior and host comparison](Green39HoleWindowReadback.lean) · [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean).

## Counting gap obstructions

Root the sample at a uniformly chosen occupied site. The \(k\) successive numbers \(f_i\) of empty sites form a uniform weak composition of \(p-k\). Counting each unrooted sample with its \(k\) possible roots gives the exact cover frequency in this model, including wraparound. After reflection we may take \(t=d\). A gap index detects a vacancy exactly when
\[
 f_i\ge m\quad\text{or}\quad(f_i\ge m-1-t\ \text{and}\ f_{i+1}\ge t).
\]
Covering is equivalent to the absence of these indices. One index can account for multiple vacant residues. [Rooting](Green39TranslationRooting.lean) · [Gap geometry](Green39PuncturedCyclicGaps.lean) · [Normalized transfer](Green39CyclicPunctureFrequency.lean) · [Reflection](Green39ReflectedGapDepth.lean).

In a uniform composition the probability of simultaneous lower bounds on distinct coordinates depends only on their sum \(v\). When \(v\le p-k\) it equals
\[
 F(v)=\binom{p-1-v}{k-1}\big/\binom{p-1}{k-1}.
\]
A single obstruction has probability \(F(m)+F(m-1)-F(m+t)\) when the three lower bounds fit. For disjoint pairs, expanding the three signed tests per pair gives an exact joint count. Two consecutive obstructions need at least \(2m-t-2\) empty sites in their three coordinates. [Exact marginal](Green39HoleGapMarginal.lean) · [Joint error](Green39SeparatedGapProbability.lean) · [Adjacent tests](Green39TouchingGapTests.lean).

Keep an obstruction only when its successor is absent. Distinct surviving indices are nonadjacent. For a prescribed number of indices, sets with two indices at cyclic distance two have one fewer free choice. The other sets use disjoint gap coordinates, and the adjacent-test estimate controls the loss from trimming. The resulting binomial moments converge to \(\theta^j/j!\), with \(\theta=e^{-c}(2-\beta)\). The probability of any change under trimming vanishes, so every point mass of the raw index count converges to the Poisson law. The proof uses the notebook’s earlier moment-inversion theorem for finite uniform samples. [Finite moment bound](Green39LocalObstructionMoments.lean) · [Raw point probabilities](Green39CriticalPunctureProfile.lean) · [Moment inversion](https://github.com/vincentkoc/solved-conjectures/pull/798).

## Finite checks and related work

A separate two-state recurrence was checked against all 1,320 choices of modulus, positive sample size, interval length and hole through order 10, with \(1\le m<p\). It counts good compositions by tracking whether the preceding gap has at least \(m-1-t\) empty sites. At order 7, length 5 and sample size 2, deleting site 1 gives zero covering samples, while deleting site 2 gives seven. To see the difference, take the complement \(E\) of the template. Two translates cover if and only if their nonzero difference lies outside \(E-E\). For the first template \(E=\{1,5,6\}\) and \(E-E\) is the full group. For the second \(E=\{2,5,6\}\) and the allowable differences are \(2,-2\). Thus a limiting monotone profile coexists with finite reversals.

Moriarty, Marchesi and Metcalfe give Poisson bounds for the gaps from independently placed connected arcs on a continuous circle. Their Propositions 1 and 2 provide a related connected-template comparison. Here the centres are sampled without replacement on a discrete circle, and each translate has the same prescribed deleted site. The previous notebook results bound successful fixed templates and direction choices. [Moriarty–Marchesi–Metcalfe](https://pmc.ncbi.nlm.nih.gov/articles/PMC1821341/) · [Fixed templates](https://github.com/vincentkoc/solved-conjectures/pull/941) · [Direction choices](https://github.com/vincentkoc/solved-conjectures/pull/952).

## Verification

Lean 4.33.1 compiled and independently kernel-replayed all 42 new modules and audited 119 named declarations. Another 84 exact-name objects from the earlier Poisson inversion development received fresh kernel replays and 326 named reports. The remaining 36 modules and 76 reports qualified from dependency-closed receipts. The independent and development objects agreed on all 120 named reports in the comparison with the pinned Green 39 predicate. The audit verified 282 pinned upstream sources and 1,405 object components. Every named declaration used only axioms among `propext`, `Classical.choice` and `Quot.sound`. [Poisson inversion input](https://github.com/vincentkoc/solved-conjectures/pull/798).
