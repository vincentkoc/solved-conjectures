# Degree bounds for sets with bounded line intersections

Any degree bound in Green’s bounded-intersection question for a line cap of \(k\ge2\) must satisfy **\(d\ge 2k-2\)**. For \(s=k-1\), every candidate \(d<2s\) fails at every prime \(p>8s(d+1)\). A set meeting every line in at most \(s+1\) points then leaves more than \(p/(4s)\) points off every nonzero curve of degree at most \(d\). The existence of any uniform degree for general \(k\) remains open. [Pinned Green 68 definitions and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/68.lean) · [Green, problem 68](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.68)

## Finite approximation profile

Choose positive integers \(M,s\) with \(2Ms<p\). In the affine plane over \(\mathbb F_p\), take the \(s\) segments
\[
  A=\bigcup_{0\le i<s}\{(x,x^2+2Mi x):1\le x\le M\}.
\]
For a degree budget \(d\ge0\), set \(t=\max(s-\lfloor d/2\rfloor,0)\). The minimum of the actual exceptional-point count over nonzero polynomials of total degree at most \(d\) lies between
\[
 t\max(M-2d,0)\quad\text{and}\quad tM.
\]
The upper bound includes an explicit polynomial. With \(M=\lfloor(p-1)/(2s)\rfloor\), dividing by \(p\) gives the limiting proportion \(t/(2s)\) for this family as primes grow with \(s,d\) fixed. This last limit follows directly from the two finite inequalities. Lean proves the finite profile and the uniform degree obstruction.

A chord on branch \(i\) has slope \(2Mi+x+x'\). The integer slope intervals for distinct branches are disjoint and fit below \(p\), so a nonvertical line can meet at most one branch twice. A vertical line contributes at most one point per branch. If the restriction of a plane polynomial to a branch vanishes identically, the monic branch equation divides the polynomial. Distinct such branches cost two degrees each. Each remaining restriction has univariate degree at most \(2d\). The nonzero abscissae keep the branch points distinct. Multiplying the equations of the first \(\min(s,\lfloor d/2\rfloor)\) branches gives the upper bound.

Green gives a stronger lower example for the special cap \(k=2\), the points \((x,x^3)\) with \(0<x<p/3\). His question for cubic approximation of arbitrary arcs remains open. Aguglia, Giuzzi and Korchmáros study minimum degrees of curves containing finite point sets, including maximal arcs. Here the construction allows a positive fraction of exceptions over prime fields. [Green, *Approximate algebraic structure*, §4.4](https://arxiv.org/abs/1404.0093) · [Aguglia, Giuzzi and Korchmáros, *Algebraic curves and maximal arcs*](https://luca-giuzzi.unibs.it/Research/Papers/Preprints/agk.pdf)

## Lean verification

`Green68LinearDegreeObstruction.finite_profile` proves both finite bounds. `large_prime_example` gives the explicit counterexamples below degree \(2s\). `necessary_degree` applies the literal uniform quantifiers to arbitrarily large primes. The separate host comparison identified the original line predicate, point count and bounded-intersection statement by definitional equality.

From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Green68LinearDegreeObstruction)` in the documented pinned environment. Lean 4.33.1 rebuilt and independently kernel-replayed eight modules. All 41 named axiom reports used axioms among `propext`, `Classical.choice` and `Quot.sound`. The upstream inventory covered 282 sources and 1,410 object components. Replay SHA-256 `9ec3e4410e415a2d09bfa7b98a495ffa4105047115ad725cc6bc55388a83e06f`.
