# The upper bound for arbitrary binary covering codes

For each \(\varepsilon>0\), every sufficiently large integer radius \(R\) has the following property. At **every sufficiently large length** \(n\) (depending on \(R,\varepsilon\)), there is a set \(C\subseteq\mathbb F_2^n\) such that \(C+B_R(n)=\mathbb F_2^n\) and
\[
 \frac{|C|\,|B_R(n)|}{2^n}
 <R\bigl(\log R+\log\log R+1+\varepsilon\bigr).
\]
All logarithms are natural. This bounds both the length limsup of the minimum density and the literal length liminf \(\tilde f(R)\) in the pinned arbitrary-subset variant. Green asks whether \(\tilde f(R)\) tends to infinity. That question remains open. The sets constructed here are arbitrary codes. [Exact all-length and Green bounds](Green40OptimizedCoveringBound.lean) · [Pinned Green 40](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/40.lean)

## Source and parameter optimization

Krivelevich, Sudakov and Vu obtained an \(O(R\log R)\) upper bound using a recursion on shorter codes. Andrey Shapiro's Theorem 1.1 gives the following upper bound for the length limsup, including the binary alphabet. For \(x>0,\ y>1,\ e^{-x}y^R<1\), set
\[
 H_R(x,y)=\frac{x\,(y/(y-1))^R}{1-e^{-x}y^R}.
\]
Shapiro uses \(y=1+R\log R\) and \(x=R\log y+2\log R\) to obtain leading coefficient one. The notebook proves the binary theorem from the finite covering predicate and retains the lower-order terms in those same parameters. [Krivelevich–Sudakov–Vu](https://people.math.ethz.ch/~sudakovb/covering-codes.pdf) · [Shapiro, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2605.19094) · [Parameter bound in Lean](Green40ShapiroCoveringBound.lean)

Let \(H_R^*\) be the infimum over **all** admissible \(x,y\). The formal calculation gives
\[
 \lim_{R\to\infty}\left(\frac{H_R^*}{R}-\log R-\log\log R\right)=1.
\]
The lower estimate here applies to the numerical expression \(H_R\). It imposes no lower bound of that size on optimal codes. [Uniform parameter lower bound](Green40CoveringParameterFloor.lean) · [Infimum and limit](Green40OptimizedCoveringBound.lean)

For the upper estimate, Shapiro’s choices give \(e^{-x}y^R=R^{-2}\) and \((y/(y-1))^R\le e^{1/\log R}\). Writing \(L=\log R+\log\log R\) leaves the envelope
\[
 R\left(L+\log(1+1/(R\log R))+2\log R/R\right)
 \frac{e^{1/\log R}}{1-R^{-2}}.
\]
After division by \(R\) and subtraction of \(L\), this tends to one. The factor \(e^{1/\log R}-1\), multiplied by \(\log R\), accounts for the constant. [Finite envelope](Green40CoveringRadiusEnvelope.lean) · [Expansion](Green40ShapiroEnvelopeExpansion.lean)

For the matching lower estimate write \(T=L+1\). Admissibility implies \(x>R\log y\). Bernoulli's inequality therefore gives
\[
 H_R(x,y)/R\ \ge\ \log y+R\log y/(y-1).
\]
When \(y\ge R\), apply \(\log z\le z-1\) to \(z=R\log R/y\) to bound the right side below by \(T\). When \(1<y<R/T\), the inequality \(\log y\ge1-1/y\) gives a lower bound of \(R/y>T\). In the remaining range \(R/T\le y<R\), the right side is at least \(2\log(R/T)\), which exceeds \(T\) for all sufficiently large \(R\). This accounts for choices of \(x,y\) that vary with \(R\). [Finite three-case estimate](Green40CoveringParameterFloor.lean)

## Finite certificate and passage to all lengths

Let \(K(n)\) be the least size of a radius-\(R\) code and \(V(s)=|B_R(s)|\). For every \(s,t,k\ge0\),
\[
 K(s+t)(2^s)^k \le k\,2^t(2^s)^k+K(t)\,2^s(2^s-V(s))^k.
\]
Among all ordered \(k\)-tuples of first-block centres, each first-block word is missed by exactly \((2^s-V(s))^k\) tuples. Choosing a tuple with at most the mean number of holes gives centres \(X\) and holes \(U\). If \(B\) is an optimal code at length \(t\), then
\[
 (X\times\mathbb F_2^t)\ \cup\ (U\times B)
\]
covers the length-\((s+t)\) cube. This proves the integer inequality before rounding \(k\) or taking limits. [Incidence count](Green40RegularCoverHoles.lean) · [Binary block construction](Green40ArbitraryBlockPatch.lean) · [Cardinality recurrence](Green40ArbitraryCoverMinimum.lean)

Take \(t=\lfloor n/y\rfloor,\ s=n-t,\ k=\lceil x\,2^s/V(s)\rceil\). The uncovered first-block fraction is at most \(e^{-x}\). At fixed \(R\) the volume ratios \(V(n)/V(t)\) and \(V(n)/V(s)\) tend to \(y^R\) and \((y/(y-1))^R\). The coefficient of the shorter code's density tends to \(e^{-x}y^R<1\). Strong induction bounds the entire sequence, and its limsup satisfies the resulting scalar inequality. [Rounded recursion](Green40ArbitraryPatchDensity.lean) · [Volume limits](Green40CoveringBlockLimits.lean) · [Scalar recurrence](Green40ContractiveLengthRecursion.lean)

## Verification

The DeepMind proof-link update covers the exponential upper bound for the linear optimum and its radius-one sanity check. Live checks of DeepMind, Open Math Agents, Left to Solve and the personal notebook found no formalization of this arbitrary-set recursion or the parameter infimum. [Green 40 issue](https://github.com/google-deepmind/formal-conjectures/issues/1596) · [Existing proof links](https://github.com/google-deepmind/formal-conjectures/pull/6954)

An independent enumeration computed all 30 minimum sizes at lengths zero through four and radii zero through five, then tested the integer bound for 630 splits and budgets. Separate checks covered 175 regular-incidence averages and 180 explicit binary repairs. At six radii from \(10^4\) through \(10^{72}\), a 170-digit calculation tested 192 admissible parameter pairs and the explicit envelope. Its normalized remainder decreased from approximately \(1.3130\) to \(1.0339\) across those radii.

Lean 4.33.1 independently replayed all eleven new modules and produced 29 fresh named axiom reports. Forty-one previously verified dependencies supplied 166 named reports. Eight additional fresh reports accompanied comparison with the pinned finite optimum, covering predicate and conjecture types. All audited declarations used only `propext`, `Classical.choice` and `Quot.sound`. The focused replay target is **Green40OptimizedCoveringBound**. [Notebook replay](../README.md#replay)
