# Rational-distance points near a side of the unit square

Let \(P=(x/q,y/q)\) have rational distances to \((0,0),(1,0),(0,1)\), where \(q>0\), \(0\le x\le q\), and \(y>0\) are integers. These three distances already force the two coordinates of \(P\) to be rational. Any common coordinate denominator clears the three distances. The results apply in particular to the original four-corner question. [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/RationalDistanceProblem.lean) · [Coordinate transfer](RationalDistanceEdgeOriginal.lean)

## An unconditional cutoff near Pythagorean directions

Take integers \(u,v,r\) with \(v>0\) and \(u^2+v^2=r^2\). Take integers \(M,T\) with \(M\ge0\), \(q\le M\min(x,q-x)\), and \(y^2\le Tq\). Put \(K=MT\). If
\[
4K|vx-uq|\le q,
\]
then
\[
q\le\max\{2vK^2,\;(1500000 K^{12})^2\}.
\]
For example, \(u/v=3/4\) gives \(r/v=5/4\). At fixed \(M,T\) this excludes a whole neighborhood of that point of the edge at large denominators, for heights \(0<y/q\le\sqrt{T/q}\). The cutoff also allows \(T\) to grow, with the horizontal neighborhood shrinking as \(1/(4vMT)\). [Original polynomial bound](RationalDistanceEdgePolynomial.lean) · [Direction estimate](RationalDistanceEdgeContact.lean)

Write \(a,b\) for the two bottom distances after multiplication by \(q\). Their positive integer gaps \(k=a-x\), \(l=b-(q-x)\) obey
\[
(k+l)y^2=2klq+kl(k+l),\qquad 2(k+l)x=2lq+(l-k)(k+l).
\]
Both gaps are at most \(K\). If \(q>2vK^2\), the neighborhood inequality forces \(vl=u(k+l)\) by integrality. The top-left distance now makes an integer square of the quartic
\[
[l(Y^2-k^2)]^2 + [(k+l)Y^2-2klY-kl(k+l)]^2
\]
at \(Y=y\). At this direction its leading coefficient \(l^2+(k+l)^2\) is a square. Completing the square up to a linear remainder gives an effective bound by the gap between consecutive integer squares. The displayed cutoff follows by bounding the coefficients in terms of \(K\). This is the classical elementary Runge argument for square leading coefficients. [Quartic](RationalDistanceEdgeQuartic.lean) · [Integer square gap](RationalDistanceEdgeRunge.lean) · [Related quartic method](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL17/Alekseyev/alekseyev3.pdf)

## A logarithmic lower bound along the whole interior of the edge

For positive integer gaps, the discriminant of the same quartic is
\[
512 k^6 l^6 (k+l)^4 \big[((k-l)^2-2l^2)((k+l)^2-2l^2)\big]^2.
\]
It is nonzero by the irrationality of \(\sqrt2\). The coefficient height is at most \(10\max(k,l)^6\). [Discriminant](RationalDistanceEdgeDiscriminant.lean) · [Coefficient estimates](RationalDistanceEdgeHeight.lean)

The Lean implication uses an explicit external height input. For integer quartics of nonzero discriminant, positive leading coefficient and coefficient height at most \(H\ge1\), an integral point \(Z^2=f(Y)\), \(Y>0\), satisfies \(\log Y\le C H^{12800}\). Theorem 2.2 of Bérczes, Evertse and Győry supplies this with \(C=16^{54272}\) by taking the number field \(\mathbb Q\), its real place, \(n=4\) and \(b=1\). The pinned comparison takes this specialization as a hypothesis. [Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4)

Writing \(d=\min(x,q-x)\), Lean then proves
\[
d^{76800}\log q\le 2C\,10^{12800}(y^2)^{76800}.
\]
In the compact portion \(q\le Md\) this yields \(\log q\le2C\,10^{12800}(M y^2/q)^{76800}\). Thus \(y/\sqrt q\) grows at least as a constant times \((\log q)^{1/153600}\) there. This conclusion already applies with only three rational distances. Earlier work studies rational distances to the corners and exclusions directly on distinguished lines. The estimates here concern shrinking neighborhoods as the denominator grows. [Global bound](RationalDistanceEdgeRepulsion.lean) · [Original compact-edge bound](RationalDistanceEdgeBounds.lean) · [T. G. Berry](https://www.numdam.org/item/ASNSP_1990_4_17_4_505_0/) · [Ji on special lines](https://arxiv.org/abs/2105.05250)

## Kernel replay

The pinned host and twelve notebook modules passed independent kernel replay on Lean 4.33.1. All 15 object parts matched the development build. The 20 embedded axiom reports, the 73 compiled declarations (including 13 named private helpers), and the five direct comparison reports used only standard axioms.

```lean
import RationalDistanceEdgeBounds

/-! Direct comparison with the distances to the four pinned unit-square corners. -/

set_option pp.fullNames true

open scoped EuclideanGeometry
open RationalDistanceProblem RationalDistanceProblem.Edge

example : UnitSquareCorners = ![!₂[0,0],!₂[1,0],!₂[1,1],!₂[0,1]] := rfl

example (P : ℝ²) (h : ∀ i, ¬ Irrational (dist P (UnitSquareCorners i))) :
    ∃ (q x y : ℤ), 0<q ∧ (q:ℝ)*P 0=x ∧ (q:ℝ)*P 1=y := common_denominator P h

example (P : ℝ²) {M T u v r q x y : ℤ} (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hw : 0≤x) (he : x≤q) (ha : 0<y) (hq : 0<q) (hM : 0≤M)
    (h₁ : q≤M*x) (h₂ : q≤M*(q-x)) (hT : y^2≤T*q)
    (hv : 0<v) (hr : u^2+v^2=r^2) (hN : 4*(M*T)*|v*x-u*q| ≤ q)
    (h : ∀ i, ¬ Irrational (dist P (UnitSquareCorners i))) :
    q.toNat ≤ max (2*v*(M*T)^2).toNat ((1500000*(M*T).toNat^12)^2) :=
  original_polynomial P hx hy hw he ha ⟨hq,hM,h₁,h₂,hT⟩ hv hr hN (h 0) (h 1) (h 3)

example (P : ℝ²) {C : ℝ} (hC : 0≤C) (H : QuarticHeightEstimate C)
    {M q x y : ℤ} (hq : 0<q) (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hw : 0≤x) (he : x≤q) (ha : 0<y) (hM : 0≤M) (hc : q≤M*min x (q-x))
    (h : ∀ i, ¬ Irrational (dist P (UnitSquareCorners i))) :
    Real.log (q:ℝ) ≤ (2*C*10^12800)*((M:ℝ)*(y:ℝ)^2/q)^76800 :=
  compact_repulsion P hC H hq hx hy hw he ha hM hc h

#print axioms RationalDistanceProblem.Edge.common_denominator
#print axioms RationalDistanceProblem.Edge.discriminant_ne_zero
#print axioms RationalDistanceProblem.Edge.original_polynomial
#print axioms RationalDistanceProblem.Edge.original_log_repulsion
#print axioms RationalDistanceProblem.Edge.compact_repulsion
```
