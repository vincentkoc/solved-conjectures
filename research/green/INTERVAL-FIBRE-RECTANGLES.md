# The exact Carbery rectangle profile for interval vertical sections

Fix \(0<\alpha\le1\). Let \(A\) range over open, nonempty subsets of the unit square of area \(\alpha\), with every vertical section an interval or empty. The supremum \(M(A)\) is taken over the areas of axis-parallel rectangles with all four vertices in \(A\). The minimum of these suprema is exactly

\[
\min_A M(A)=(1-\sqrt{1-\alpha})^2.
\]

A symmetric open diagonal strip attains the minimum at every density. A supremum over rectangles is necessary for open sets. The greatest uniform constant \(c\) in the conclusion of Green 85 restricted to this class is \(1/4\). In fact a rectangle in each admissible set has area strictly larger than \(\alpha^2/4\). Horizontal sections may be disconnected. [Exact extremal profile](Green85IntervalRectangleProfile.lean) · [best constant and host restriction](Green85IntervalSharpConstant.lean)

## The two section estimates

For \(0<t<1\) let \(B_t\) be the set of points \((x,y)\) for which both \((x,y)\) and \((x,y+t)\) lie in \(A\). An interval of length \(\ell\) loses at most \(t\) of its measure when intersected with its translate by \(-t\). Integrating in \(x\) gives \(|B_t|\ge\alpha-t\). If every rectangle has area at most \(R\), each horizontal section of \(B_t\) has diameter at most \(R/t\). These sections occur at heights between zero and \(1-t\), so \(|B_t|\le(1-t)R/t\). [Vertical loss](Green85IntervalOverlap.lean) · [horizontal cap](Green85IntervalRectangleCap.lean)

Put \(r=1-\sqrt{1-\alpha}\), so \(\alpha=2r-r^2\). For \(r<1\), taking \(t=r\) gives \(R\ge r^2\). At \(\alpha=1\) the inequality holds for all \(t<1\), forcing \(R\ge1\). For the reverse inequality take \(A=\{(x,y)\in(0,1)^2:|x-y|<r\}\). The strip has area \(2r-r^2\). The width and height of any rectangle with four vertices in the strip sum to at most \(2r\), so its area is at most \(r^2\). As \(r\) decreases to zero the ratio \(r^2/(2r-r^2)^2\) tends to \(1/4\). [Optimization](Green85IntervalOptimalCap.lean) · [strip cap](Green85IntervalDiagonalBand.lean) · [exact strip measure](Green85IntervalStripArea.lean)

## Relation to Green 85

Carbery, Christ and Wright posed the unrestricted measurable-set question. Gibson used diagonal strips in Section 1.2 and Appendix B of his thesis. The finite matrix argument in OMA reduction 1 of Green 85 contains a bound with \(K=64\) for interval rows. The present calculation gives the continuous sharp profile at each density under the interval-section condition. [Carbery–Christ–Wright, Section 6](https://doi.org/10.1090/S0894-0347-99-00309-4) · [Gibson’s thesis](https://era.ed.ac.uk/handle/1842/14905) · [OMA finite interval rows](https://github.com/lefttosolve2/open-math-agents/pull/17148)

Vjekoslav Kovač’s 2026 preprint gives a quantitative negative answer in the unrestricted case. Its lower-bound argument also uses overlaps with vertical translates and diameter bounds on horizontal sections. Its Lean repository already contains the literal negation of the pinned statement. The section restriction here is the only extra hypothesis in the direct comparison to Green’s open-set formulation. [Green 85 at the pin](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/85.lean) · [Kovač, Sections 2–3](https://hexagonmath.org/pdf/2611.01444v1) · [original formal disproof](https://github.com/VjekoKovac/lean-carbery-rectangle/blob/40c986f4ba9ff97b56cfe010af2a84de3d7d48b1/Carbery/Consequences.lean)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed nine notebook modules. All 52 named axiom reports matched across development objects, independent objects and the pinned host comparison, using only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison verified the original rectangle assertion, its exact interval-section restriction and the extremal profile. The pinned inventory covered 282 upstream sources and 1,410 object components. A separate finite check tested the two slice counts on all 14,641 four-column interval configurations.
