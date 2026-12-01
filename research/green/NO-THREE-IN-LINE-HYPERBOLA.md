# The modular hyperbola lower bound for the no-three-in-line grid

For each real \(d<3/2\) and every sufficiently large \(N\),
\[
 dN\ \le\ \mathrm{Green72.AllowedSetSize}(3,N).
\]
Hall, Jackson, Sudbery and Wild proved this lower bound in 1975. The notebook formalizes it for the extremum in Green 72. In particular, for each odd prime \(p\), each nonzero \(c\in\mathbb F_p\), and each \(N\ge2p\), it constructs exactly \(3(p-1)\) points of \(\{0,\ldots,N-1\}^2\) with no three collinear over \(\mathbb R\). Whether the maximum is eventually strictly less than \(2N\) remains open. [Hall, Jackson, Sudbery and Wild](https://doi.org/10.1016/0097-3165(75)90043-6) · [Kovács, Nagy and Szabó, Construction 2.7 and Theorem 2.8](https://arxiv.org/html/2508.07632v1#S2.SS2) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/72.lean) · [All-grid theorem](Green72UnconditionalGridDensity.lean.in)

## Three lifts per residue pair

Write \(p=2h+1\). For a residue pair \(ab=c\) choose integer representatives \(1\le a,b<p\). Put \(X=a+p\) for \(a\le h\) and \(X=a-p\) otherwise. Let \((Y,Z)=(b,b+p)\) for \(b\le h\) and \((Y,Z)=(b+p,b)\) otherwise. Keep the three corners
\[
 (X,Y),\quad(a,Y),\quad(X,Z).
\]
Translating all abscissae by \(h\) puts the result in the \(2p\) square. This is the three-corner selection in Kovács, Nagy and Szabó’s description of the Hall–Jackson–Sudbery–Wild construction. There are \(p-1\) different residue pairs, and their three lifts are distinct. [Window and residues](Green72CentralWindow.lean) · [Counting in the pinned grid](Green72HallJacksonSudberyWild.lean)

Suppose three retained points are collinear. For their reductions \((x,u),(y,v),(z,w)\) the integer determinant vanishes modulo \(p\). On the modular hyperbola, multiplying the determinant by \(xyz\) gives \(c(y-x)(z-x)(z-y)\). Two abscissae agree, and the corresponding ordinates agree because \(c\ne0\). Two different lifts of that residue pair determine a horizontal, vertical or slope-\(\pm1\) line. An axis direction forces the third point into the same residue pair. On a rising diagonal the other possible pair is \((-b,-a)\). On a falling diagonal it is \((b,a)\). In both cases the three-corner selection excludes the possible partner from a line already containing two lifts. Finally, three corners in a single residue class are noncollinear. [Field identity](Green72HyperbolaSecants.lean) · [Reflected classes](Green72DiagonalFibres.lean) · [Integral lifts](Green72ThreeCornerLift.lean) · [No collinear triple](Green72LiftedGridIncidences.lean)

For the all-grid conclusion fix \(0<b<1/2\). The prime number theorem supplies a prime \(bN<p\le N/2\) for all sufficiently large \(N\). Taking \(3b>d\) absorbs the three-point loss in \(3(p-1)\). The two earlier notebook modules give proportional prime intervals from the weak prime number theorem. The final source supplies `WeakPNT` from the PNT+ Wiener proof. [Prime intervals](Green39PrimeLogApproximation.lean) · [Chebyshev comparison](Green39ThetaSpacingInput.lean) · [All-size transfer](Green72AsymptoticLowerBound.lean) · [PNT+ Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

## Verification and replay

The proof uses Lean 4.33.1, the pinned definition of collinearity over the real plane, the natural-coordinate grid, and the supremum defining the extremum. The comparison checks both eventual propositions in the upstream file. The finite construction and the all-grid estimate with its prime-number-theorem hypothesis use ordinary notebook modules. The unconditional specialization uses the original PNT+ sources at `55270df807213fc3584523d09e0311d7dc073ff5`, with LeanArchitect at `0f5bc0209ae02a7fb0cfe7d113d4094542cee221`. [LeanArchitect revision](https://github.com/hanwenzhu/LeanArchitect/tree/0f5bc0209ae02a7fb0cfe7d113d4094542cee221) · [Pinned Green 72](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/72.lean)

Set `FC` and `NOTEBOOK` to the pinned Formal Conjectures checkout and this notebook. Set `WIENER_ROOT` to the compiled dependency root for those original sources. In a disposable snapshot, materialize the final integration module and run the exact-name replay.

~~~sh
work=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$work"
module=Green72UnconditionalGridDensity
cp "$work/research/green/$module.lean.in" "$work/research/green/$module.lean"
(cd "$FC" && lake env sh -c '
  export LEAN_PATH="$2:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  exec python3 "$1/scripts/replay-research" Green72UnconditionalGridDensity
' _ "$work" "$WIENER_ROOT")
~~~

The independent run rebuilt and kernel-replayed eight new modules, two published notebook modules and 15 PNT+/LeanArchitect modules. The 37 new declaration reports, five published notebook reports and `WeakPNT` matched all 43 reports from the development objects and the host comparison. Each report used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The original Wiener file also contains unfinished auxiliary declarations outside the proof of `WeakPNT`. Every external source blob matched its Git revision. The pin inventory covered 282 Formal Conjectures sources and 1,410 object components. Enumeration of all 68 choices of odd prime \(p\le19\) and nonzero \(c\) checked the stated cardinalities and all 855,304 triples. Independent replay log SHA-256 `30eaa7399379c24be34070fed4f410aad1a76642cd5fd016be37480be89b22ad`.
