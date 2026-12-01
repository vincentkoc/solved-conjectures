# Finite rational tests for Moser’s convex worm problem

Let \(C\) be the infimum of the areas of convex measurable subsets of the plane that contain a rotated and translated copy of every worm. At the pinned source a worm is the range of a 1-Lipschitz map on \([0,1]\), and the linear part of a placement has determinant one. These are the predicates used below. [Moser’s problem, constant 13a](https://teorth.github.io/optimizationproblems/constants/13a.html) · [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/MoserWorm.lean)

For each positive integer \(m\), let \(L_m\) be the infimum of the convex-hull areas over placements of the finite rational templates described below. The placements of distinct templates are independent. Then
\[
 L_m\le C\le (1+14\pi/m)^2 L_m\le(1+44/m)^2 L_m.
\]
In particular \(L_m\to C\). For \(m\ge44\), the explicit interval \([L_m,L_m+132/m]\) contains \(C\). Every configuration gives a polygon which becomes a genuine universal convex cover after dilation by \(1+14\pi/m\). The remaining optimization is over finitely many planar rotations and translations. The exact area and shape of an optimal cover remain open. [Area bounds and additive precision](MoserWormRationalArea.lean)

## The finite optimization

Use the integer square \([-m^2,m^2]^2\). Enumerate all ordered tuples of \(m+1\) points on this lattice and retain a tuple exactly when each successive squared Euclidean distance is at most \((m+4)^2\). Divide each coordinate by \(m(m+4)\). Include one further template consisting of the four corners of the square \([-1/6,1/6]^2\). Independently place each point cloud by a direct rigid motion and take the convex hull of their union. Its area is the function defining \(L_m\). The tuple filter uses decidable integer arithmetic, and `position_coordinate` identifies each Lean real coordinate with its specified rational value. There are at most \(1+(2m^2+1)^{2(m+1)}\) templates, each with at most \(\max(4,m+1)\) vertices. [Integer words](MoserWormGridWords.lean) · [Finite configurations and vertex bound](MoserWormFinitePlacements.lean)

The polygonal interpolation of any accepted tuple moves at speed at most one and visits its vertices at the prescribed times. The three-sided U-shaped arc of total length one visits the square corners. Every actual convex cover therefore contains some configuration polygon, proving the lower bound. Norwood and Poole describe the U-shaped test explicitly. Earlier finite-family numerical lower bounds include those of Khandhawit, Pagonakis and Sriswasdi and the later preprint of Keller. [Polygonal tests](MoserWormPolygonalTests.lean) · [Square test](MoserWormSquareTest.lean) · [Norwood–Poole, §1](https://doi.org/10.1007/s00454-002-0774-3) · [Khandhawit–Pagonakis–Sriswasdi](https://arxiv.org/abs/1101.5638) · [Keller](https://arxiv.org/abs/2609.21968)

Conversely, translate a worm to start at the origin. At each time \(j/m\), multiply its coordinates by \(m^2\) and round down. The two coordinate errors give Euclidean error at most two before rescaling. Adjacent rounded samples are at distance at most \(m+4\), so they form an accepted word. After rescaling, every point of the original worm is within \(7/m\) of a template point. The square forces an inball of radius \(1/(2\pi)\). Convexity absorbs this additive error into the stated dilation, using a translation which can depend on the placed worm. Finally a disk of radius \(1/2\) centered at the worm’s midpoint covers its trace. This bounds \(C\le1\) and gives the additive precision. [Rounding](MoserWormRationalGrid.lean) · [Dilation and shifted placements](MoserWormCoverDilation.lean)

A complementary bound uses at most \(9^m\) template curves and the factor \((1+6\pi/m)^2\). Those templates are chosen from attained grid codes, and the candidates are convex hulls of one disk and finitely many points. This smaller family gives the tighter relative inequality. The rational family above supplies explicit input data and polygonal candidates. Panraksa, Wetzel and Wichiramala give counterexamples to exact universality testing at any fixed number of links. Wetzel and Wichiramala prove a qualitative covering theorem by approximation with simple polygonal arcs. Here each finite level specifies the vertices and an area error, which tends to zero with the mesh. [Grid-code estimate](MoserWormFiniteArea.lean) · [Panraksa–Wetzel–Wichiramala](https://doi.org/10.1007/s00454-006-1258-7) · [Wetzel–Wichiramala, Theorem 2 and Lemma 3](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2010/0001/0001/JOC-2010-0001-0001-a005.pdf)

## Pinned comparison and replay

The independent replay used Lean 4.33.1, the pinned canonical module, seven previously kernel-checked grid-code modules, and seven freshly rebuilt rational-test modules with byte-identical development and independent objects. All 152 compiler-owned named declarations, including eight private declarations, have matching reports using at most `propext`, `Classical.choice` and `Quot.sound`. The ten reports and six typed statements below were checked independently in both environments. The numerical value of \(L_m\) has not been evaluated.

```lean
import MoserWormFiniteArea
import MoserWormRationalArea

/-! Direct comparisons with the pinned rotation-and-translation worm predicates and area. -/

set_option pp.fullNames true

open MoserWorm MoserWorm.FiniteTests MoserWorm.RationalTests MeasureTheory Set Filter
open scoped ENNReal Topology

#check MoserWorm.convex_mosers_worm_problem

example : convexWormCoverConstant =
    sInf {v | ∃ X ∈ WormCovers, Convex ℝ X ∧ volume X = v} := rfl

example (X : Set Plane) : X ∈ WormCovers ↔ MeasurableSet X ∧
    ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' X := Iff.rfl

example (w : Set Plane) : w ∈ Worms ↔
    ∃ f : Icc (0 : ℝ) 1 → Plane, LipschitzWith 1 f ∧ range f = w := Iff.rfl

example {m : ℕ} (hm : 0 < m) :
    placementArea m ≤ sInf {v | ∃ X ∈ WormCovers, Convex ℝ X ∧ volume X = v} ∧
    sInf {v | ∃ X ∈ WormCovers, Convex ℝ X ∧ volume X = v} ≤
      ENNReal.ofReal ((1+44/(m:ℝ))^2) * placementArea m := rational_sandwich hm

example {m : ℕ} (hm : 44 ≤ m) :
    (⨅ p : Configuration m, volume (convexHull ℝ (allVertices p : Set Plane))) ≤
      convexWormCoverConstant ∧ convexWormCoverConstant ≤
      (⨅ p : Configuration m, volume (convexHull ℝ (allVertices p : Set Plane))) +
        ENNReal.ofReal (132/(m:ℝ)) := precision hm

example : Tendsto placementArea atTop
    (𝓝 (sInf {v | ∃ X ∈ WormCovers, Convex ℝ X ∧ volume X = v})) := original_limit

#print axioms MoserWorm.FiniteTests.area_sandwich
#print axioms MoserWorm.RationalTests.rational_near
#print axioms MoserWorm.RationalTests.genuine
#print axioms MoserWorm.RationalTests.passes_inball
#print axioms MoserWorm.RationalTests.vertex_bound
#print axioms MoserWorm.RationalTests.position_coordinate
#print axioms MoserWorm.RationalTests.original_sandwich
#print axioms MoserWorm.RationalTests.rational_sandwich
#print axioms MoserWorm.RationalTests.precision
#print axioms MoserWorm.RationalTests.original_limit
```

From the pinned Lake environment run `lake env python3 "$runner" MoserWormFiniteArea MoserWormRationalArea`, with `runner` the notebook’s `scripts/replay-research`.
