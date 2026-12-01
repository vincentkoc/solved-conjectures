import SubprimeTwoRunPlanEncoding

/-! An exhaustive subdivision of the two run intervals and four reciprocal-divisor intervals.
Every positive or negative leaf uses the integer four-corner test. Each surviving cell is checked against its integer labels.
The compact strings describe subdivisions only; the Lean kernel checks every inequality. -/

set_option pp.fullNames true
set_option maxRecDepth 50000
set_option maxHeartbeats 24000000

namespace Arxiv.«1207.5099».TwoRun

private theorem region01 : Classified (⟨⟨0,4⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨0,4⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++*p\\q^q]++*q\\p^+-q^-p^q]p]q[p[qWpWqOpO+++++++++-p\\q^q]++-q^-p^q]p]q[p[qWpWqOpOsA+++++++++-q\\p^+-q^-p^q]p]q[p[qWpWqOpO+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]q[p[qWpWqOpOsAtA+++++++++-p\\q^q]++-q^-p^q]p]q[p[qWpWqOpO+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]q[p[qWpWqOpOtAsB") (⟨⟨0,1⟩,⟨0,4⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-q\\p^+-q^-p^q]p]q[p[qWpWqOpO+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]q[p[qWpWqOpOsA+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]q[p[qWpWqOpOsB") (⟨⟨2,4⟩,⟨0,4⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨5,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-p\\q^q]++-q^-p^q]p]+++-p\\q^++-p\\q^++-p\\q^sIsHq]++-q^-p^+-q^-p^+-q^-p^sIsHq]p]sGq[p[qWpWqOpO+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]+++-p\\q^++-p\\q^++-p\\q^sIsHq]++-q\\p^++-q\\p^++-q\\p^sIsH+-q^-p^+-q^-p^+-q^-p^sIsHq]p]sGq[p[qWpWqOpOtA") (⟨⟨0,1⟩,⟨5,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]+++-p\\q^++-p\\q^++-p\\q^sIsHq]++-q\\p^++-q\\p^++-q\\p^sIsH+-q^-p^+-q^-p^+-q^-p^sIsHq]p]sGq[p[qWpWqOpO") (⟨⟨2,4⟩,⟨5,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region02 : Classified (⟨⟨5,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++++-q\\p^+-q^-p^q]p]+++-q\\p^++-q\\p^++-q\\p^tItH+-q^-p^+-q^-p^+-q^-p^tItHq]p]tGq[p[qWpWqOpO+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]+++-p\\q^++-p\\q^++-p\\q^tItHq]++-q\\p^++-q\\p^++-q\\p^tItH+-q^-p^+-q^-p^+-q^-p^tItHq]p]tGq[p[qWpWqOpOsA+++++++++-p\\q^q]++-q\\p^+-q^-p^q]p]+++-p\\q^++-p\\q^++-p\\q^tItHq]++-q\\p^++-q\\p^++-q\\p^tItH+-q^-p^+-q^-p^+-q^-p^tItHq]p]tGq[p[qWpWqOpOsB") (⟨⟨5,9⟩,⟨0,4⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .p 14 (by decide +kernel)
    · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨0,14⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .q 14 (by decide +kernel)
      · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨0,14⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .p 22 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨15,22⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .q 22 (by decide +kernel)
          · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨15,22⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
          · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨23,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .p 26 (by decide +kernel)
            · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨23,26⟩,⟨23,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
            · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨23,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .q 26 (by decide +kernel)
              · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨23,26⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
              · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨27,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .t 6 (by decide +kernel)
                · exact Plan.sound (Plan.unpack "+++-p\\q^q]++-q\\p^+-q^-p^q]p]+++-p\\q^++-p\\q^++-p\\q^sIsHq]++-q\\p^++-q\\p^++-q\\p^sIsH+-q^-p^+-q^-p^+-q^-p^sIsHq]p]sG") (⟨⟨5,6⟩,⟨5,9⟩,⟨27,30⟩,⟨27,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
                · exact Plan.sound (Plan.unpack "+++-p\\q^++-p\\q^++-p\\q^tItHq]++-q\\p^++-q\\p^++-q\\p^tItH+-q^-p^+-q^-p^+-q^-p^tItHq]p]+++-p\\q^++-p\\q^++-p\\q^sIsH++-p\\q^++-p\\q^tI++-p\\q^++-p\\q^sI++-p\\q^++-p\\q^sItIsHtHq]++-q\\p^++-q\\p^++-q\\p^sIsH++-q\\p^++-q\\p^tI++-q\\p^++-q\\p^sI++-q\\p^++-q\\p^sItIsHtH+-q^-p^+-q^-p^+-q^-p^sIsH+-q^-p^+-q^-p^tI+-q^-p^+-q^-p^sI+-q^-p^+-q^-p^sItIsHtHq]p]sG") (⟨⟨7,9⟩,⟨5,9⟩,⟨27,30⟩,⟨27,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region03 : Classified (⟨⟨0,4⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "++++++++*-p\\u^u]+*-u\\p^*-u^-p^u]p]u[p[uWpWuOpO+++++++++-pZpYu^u]u[+++-u^u]+-p^-u]p]u[p[uWpWuOpOsA+++++++++-uZuYp^p]++-u^u]+-p^-u]p]u[p[uWpWuOpO++++++++-pYu^u]u[+++-uYp^p]++-u^u]+-p^-u]p]u[p[uWpWuOpOsAtA+++++++++-pZ+-pZsCpYu^u]u[+++-u^u]+-p^-u]p]u[p[uWpWuOpO++++++++-pX+-pXsC-pYu^u]u[+++-uX+-uXsC-uYp^p]++-u^u]+-p^-u]p]u[p[uWpWuOpOtAsB") (⟨⟨0,1⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-uZ+-uZtCuYp^p]++-u^u]+-p^-u]p]u[p[uWpWuOpO++++++++-pX+-pXtC-pYu^u]u[+++-uX+-uXtC-uYp^p]++-u^u]+-p^-u]p]u[p[uWpWuOpOsA++++++++-pX+-sD-pXsC+-pX-sCtC-pYu^u]u[+++-uX+-uXsC+-tD-uX-sCtC-uYp^p]++-p\\-u^u]+-u\\-p^-u]p]u[p[uWpWuOpOsB") (⟨⟨2,4⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,1⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 0 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++++-pZpYu^u]++++-pZpYu^++*-pZpYu^++-pX-pYu^sIsHu]sGu[++++++*uZuYp^+++-uZuYp^sIsHp]sG++-u^u]+-p^-u]p]++-u^+-u^+-u^sIsHu]+-p^+-p^+-p^sIsH-u]p]sGu[p[uWpWuOpO") (⟨⟨0,0⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++++++-pUpSu^sIsHu]sGu[uW+++++-pX-pYu^u]+++-pX-pYu^+-u^+-u^sIsHu]sGu[+++-uX-uYp^p]+++-uX-uYp^++-uX-uYp^+-p^sIsHp]sG++-u^u]+-p^-u]p]++-u^+-p\\-u^+-p\\-u^sIsHu]+-p^+-u\\-p^+-u\\-p^sIsH-u]p]sGu[p[uWpWuOpO") (⟨⟨1,1⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++++-pRpQ-pS++-pR+-pRtDpQ-pStCu^sIsHu]sGu[uW+++++++++-uVuUuS++-uUuStCp^sIsHp]sGp[+++-u^u]++-u^+-u^+-u^sIsHu]sGu[+++-uX-tC-uYp^p]++-p^+-p^+-p^sIsHp]sG++-p\\-u^u]+-u\\-p^-u]p]++-p\\-u^+-p\\-u^+-p\\-u^sIsHu]+-u\\-p^+-u\\-p^+-u\\-p^sIsH-u]p]sGu[p[uWpWuOpO") (⟨⟨2,4⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region04 : Classified (⟨⟨5,9⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 1 (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨0,1⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 0 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++++*pZpYu^+++-pZpYu^tItHu]tGu[++++-uZuYp^p]++++-uZuYp^++*-uZuYp^++-uX-uYp^tItHp]tG++-u^u]+-p^-u]p]++-u^+-u^+-u^tItHu]+-p^+-p^+-p^tItH-u]p]tGu[p[uWpWuOpO") (⟨⟨5,9⟩,⟨0,0⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++++-uUuSp^tItHp]tGp[++++-pX-pYu^u]+++-pX-pYu^++-pX-pYu^+-u^tItHu]tGu[+++-uX-uYp^p]+++-uX-uYp^+-p^+-p^tItHp]tG++-u^u]+-p^-u]p]++-u^+-p\\-u^+-p\\-u^tItHu]+-p^+-u\\-p^+-u\\-p^tItH-u]p]tGu[p[uWpWuOpO") (⟨⟨5,9⟩,⟨1,1⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "++++++++++++-pVpUpS++-pUpSsCu^tItHu]tGu[uW++++++++-uRuQ-uS++-uR+-uRsDuQ-uSsCp^tItHp]tGp[++++-pX-sC-pYu^u]++-u^+-u^+-u^tItHu]tGu[++-p^p]++-p^+-p^+-p^tItHp]tG++-p\\-u^u]+-u\\-p^-u]p]++-p\\-u^+-p\\-u^+-p\\-u^tItHu]+-u\\-p^+-u\\-p^+-u\\-p^tItH-u]p]tGu[p[uWpWuOpO") (⟨⟨5,9⟩,⟨2,4⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region05 : Classified (⟨⟨5,9⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .p 14 (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++++++++-pBpA-pC-pGu^sItIsHtHu]sGtGu[uWuO") (⟨⟨5,9⟩,⟨5,9⟩,⟨0,14⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .u 14 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "++++++++++++-uBuA-uC-uGp^sItIsHtHp]sGtGp[pW") (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨31,31⟩,⟨0,14⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨31,31⟩,⟨15,30⟩,⟨31,31⟩⟩ : Rectangle) .p 22 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++++-pR+-pRtFpQ-pSu^sIsHu]sG++++++-pUpSu^tItHu]+++++-pQ-pSu^sIsH++++-pUpSu^tI++++-pVpUpSu^++-pP-pQ-pSu^sI+++-pT-pUpSu^+-u^sItIsHtHu]sGtGu[uW") (⟨⟨5,9⟩,⟨5,9⟩,⟨15,22⟩,⟨31,31⟩,⟨15,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨31,31⟩,⟨15,30⟩,⟨31,31⟩⟩ : Rectangle) .u 22 (by decide +kernel)
        · exact Plan.sound (Plan.unpack "++++++++-uUuSp^sIsHp]sG++++++-uR+-uRsFuQ-uSp^tItHp]++++++-uUuSp^sIsH+++-uQ-uSp^tI++++-uVuUuSp^+++-uT-uUuSp^sI++-uP-uQ-uSp^+-p^sItIsHtHp]sGtGp[") (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨31,31⟩,⟨15,22⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨31,31⟩,⟨23,30⟩,⟨31,31⟩⟩ : Rectangle) .p 26 (by decide +kernel)
          · exact Plan.sound (Plan.unpack "+++-u^u]++-u^+-u^+-u^sIsHu]sG++-u^+-u^+-u^tItHu]++-u^+-u^+-u^sIsH+-u^+-u^tI+-u^+-u^sI+-u^+-u^sItIsHtHu]sGtGu[") (⟨⟨5,9⟩,⟨5,9⟩,⟨23,26⟩,⟨31,31⟩,⟨23,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
          · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨31,31⟩,⟨23,30⟩,⟨31,31⟩⟩ : Rectangle) .u 26 (by decide +kernel)
            · exact Plan.sound (Plan.unpack "++-p^p]++-p^+-p^+-p^sIsHp]sG++-p^+-p^+-p^tItHp]++-p^+-p^+-p^sIsH+-p^+-p^tI+-p^+-p^sI+-p^+-p^sItIsHtHp]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨31,31⟩,⟨23,26⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
            · exact Plan.sound (Plan.unpack "++-p\\-u^u]+-u\\-p^-u]p]++-p\\-u^+-p\\-u^+-p\\-u^sIsHu]+-u\\-p^+-u\\-p^+-u\\-p^sIsH-u]p]sG++-p\\-u^+-p\\-u^+-p\\-u^tItHu]+-u\\-p^+-u\\-p^+-u\\-p^tItH-u]p]++++++*u\\p\\sItIsHtH+-p\\-u^+-p\\-u^+-p\\-u^sIsH+-p\\-u^+-p\\-u^tI+-p\\-u^+-p\\-u^sI+-p\\-u^+-p\\-u^sItIsHtHu]+-u\\-p^+-u\\-p^+-u\\-p^sIsH+-u\\-p^+-u\\-p^tI+-u\\-p^+-u\\-p^sI+-u\\-p^+-u\\-p^sItIsHtH-u]p]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨31,31⟩,⟨27,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region06 : Classified (⟨⟨0,4⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 1 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,1⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 1 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,1⟩,⟨0,1⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 0 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++-v^v]v[vWvO++++-p^p]p[pW+++++*pT-pUpS-v^v]v[vW++++*vT-vUvS-p^p]p[++++-pZpYv\\-v]v[+++-vZvYp\\-p]+-v\\-p\\-v]-p]v[p[vWpWvOpO+++++++-pBpA-pC-pGv^v]v[vWvO++++++-vBvA-vC-vGp^p]p[pW++++-v^v]v[vW+++-p^p]p[+++-v^v]v[++-p^p]++-v\\p\\*-p\\-v^v]*-v\\-p^-v]p]v[p[vWpWvOpOsA") (⟨⟨0,0⟩,⟨0,1⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++-v^v]v[vWvO++++-p^p]p[pW++++-v^v]v[vW+++-p^p]p[++++-pZpY-v^v]v[+++-vZvY-p^p]++-v\\p\\-v]-p]v[p[vWpWvOpO++++++++-pT-pUpSv^v]v[vW+++++-vT-vUvSp^p]p[+++-v^v]v[++-p^p]++-p\\-v^v]+-v\\-p^-v]p]v[p[vWpWvOpOsA") (⟨⟨1,1⟩,⟨0,1⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++-pP-pQ-pS+-pQ-pSsCv^v]v[vW++++-vP-vQ-vS+-vQ-vSsCp^p]p[+++-v^v]v[++-p^p]++-p\\-v^v]+-v\\-p^-v]p]v[p[vWpWvOpO+++++++++-pVpUpS+sCv^v]v[vW++++++-vVvUvS+sCp^p]p[+++-v^v]v[++-p^p]++-p\\-v^v]+-v\\-p^-v]p]v[p[vWpWvOpOtA") (⟨⟨0,1⟩,⟨2,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++-v^v]v[vWvO++++-p^p]p[pW++++-v^v]v[vW+++-p^p]p[++++-pZ+-pZtCpY-v^v]v[+++-vZ+-vZtCvY-p^p]++-v\\p\\-v]-p]v[p[vWpWvOpO++++++++-pUpS++-pUpStCv^v]v[vW+++++-vUvS++-vUvStCp^p]p[+++-v^v]v[++-p^p]++-p\\-v^v]+-v\\-p^-v]p]v[p[vWpWvOpOsA+++++++-v^v]v[++-p^p]++-p\\-v^v]+-v\\-p^-v]p]v[p[vWpWvOpOsB") (⟨⟨2,4⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region07 : Classified (⟨⟨0,4⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 1 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,1⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 0 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++-pQ-pSv^v]++++-pRpQ-pSv^+++*pT-pUpSv^+sIsHv]sGv[vW++++-vQ-vSp^p]++++-vRvQ-vSp^+++*vT-vUvSp^+sIsHp]sGp[+++-v^v]++-v^+-v^++-pX-pYv^sIsHv]sGv[++-p^p]++-p^+-p^++-vX-vYp^sIsHp]sG++-p\\-v^v]+-v\\-p^-v]p]++-p\\-v^+-p\\-v^+*p\\-v^sIsHv]+-v\\-p^+-v\\-p^+*v\\-p^sIsH-v]p]sGv[p[vWpWvOpO") (⟨⟨0,0⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++-v^v]++-v^+-v^++-pYv^sIsHv]sGv[++-p^p]++-p^+-p^++-vYp^sIsHp]sG++-p\\-v^v]+-v\\-p^-v]p]++-p\\-v^+-p\\-v^+-v^sIsHv]+-v\\-p^+-v\\-p^+-p^sIsH-v]p]sGv[p[vWpWvOpO") (⟨⟨1,1⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++-v^v]++-v^++-pX+-pXtC-pYv^+++-pZ+-pZtCpYv^sIsHv]sGv[++-p^p]++-p^++-vX+-vXtC-vYp^+++-vZ+-vZtCvYp^sIsHp]sG++-p\\-v^v]+-v\\-p^-v]p]++-p\\-v^+-p\\-v^+-v^sIsHv]+-v\\-p^+-v\\-p^+-p^sIsH-v]p]sGv[p[vWpWvOpO") (⟨⟨2,4⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region08 : Classified (⟨⟨5,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨0,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 1 (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨0,1⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 0 (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨0,0⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .p 14 (by decide +kernel)
        · exact Plan.sound (Plan.unpack "+++++**tF-pA-pC-pGv^v]++*-pA-pC-pGv^+*-pA-pC-pGv^++++**pNpMpKpGv^tItHv]tGv[vWvO") (⟨⟨5,9⟩,⟨0,0⟩,⟨0,14⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
        · exact Plan.sound (Plan.unpack "++++**tF-vA-vC-vGp^p]++*-vA-vC-vGp^+*-vA-vC-vGp^++++**vNvMvKvGp^tItHp]tGp[pW++++-v^v]++-v^+-v^+-v^tItHv]tGv[vW+++-p^p]++-p^+-p^+-p^tItHp]tGp[++++-pZpY-v^v]+++-pZpY-v^++-pZpY-v^+-v^tItHv]tGv[+++-vZvY-p^p]+++-vZvY-p^++-vZvY-p^+-p^tItHp]tG++-v\\p\\-v]-p]++-v\\p\\++-v\\p\\++-v\\p\\tItH--*-p\\-v^tItHv]--*-v\\-p^tItH-v]p]tGv[p[vWpWvO") (⟨⟨5,9⟩,⟨0,0⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "++++++++-pUpSv^v]+++++-pVpUpSv^+tHv]tGv[vW+++++-vUvSp^p]+++++-vVvUvSp^+tHp]tGp[+++-v^v]++-v^+-v^+*-pX-pYv^tItHv]tGv[++-p^p]++-p^+-p^+*-vX-vYp^tItHp]tG++-p\\-v^v]+-v\\-p^-v]p]++-p\\-v^+-p\\-v^+-p\\-v^tItHv]+-v\\-p^+-v\\-p^+-v\\-p^tItH-v]p]tGv[p[vWpWvOpO") (⟨⟨5,9⟩,⟨1,1⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++-v^v]++-v^+-+-pXsC-pYv^++-pX+-pXsC-pYv^tItHv]tGv[++-p^p]++-p^+-+-vXsC-vYp^++-vX+-vXsC-vYp^tItHp]tG++-p\\-v^v]+-v\\-p^-v]p]++-p\\-v^+-p\\-v^+-v^tItHv]+-v\\-p^+-v\\-p^+-p^tItH-v]p]tGv[p[vWpWvOpO") (⟨⟨5,9⟩,⟨2,4⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .p 14 (by decide +kernel)
    · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨0,14⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .v 14 (by decide +kernel)
      · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,14⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨15,30⟩,⟨31,31⟩,⟨31,31⟩,⟨15,30⟩⟩ : Rectangle) .p 22 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨15,22⟩,⟨31,31⟩,⟨31,31⟩,⟨15,30⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨31,31⟩,⟨31,31⟩,⟨15,30⟩⟩ : Rectangle) .v 22 (by decide +kernel)
          · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨31,31⟩,⟨31,31⟩,⟨15,22⟩⟩ : Rectangle) (by decide +kernel)
          · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨23,30⟩,⟨31,31⟩,⟨31,31⟩,⟨23,30⟩⟩ : Rectangle) .p 26 (by decide +kernel)
            · exact Plan.sound (Plan.unpack "+++-v^v]++-v^++-pX-pYv^+++-pZpYv^sIsHv]sG++-v^++-pX-pYv^++-pX-pYv^tItHv]+++-pX-pYv^++-pX-pYv^+++-pZpYv^sIsH++-pX-pYv^++-pYv^tI++-pX-pYv^+++-pZpYv^sI++-pYv^+++-pZpYv^sItIsHtHv]sGtGv[") (⟨⟨5,9⟩,⟨5,9⟩,⟨23,26⟩,⟨31,31⟩,⟨31,31⟩,⟨23,30⟩⟩ : Rectangle) (by decide +kernel)
            · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨31,31⟩,⟨31,31⟩,⟨23,30⟩⟩ : Rectangle) .v 26 (by decide +kernel)
              · exact Plan.sound (Plan.unpack "++-p^p]++-p^++-vX-vYp^+++-vZvYp^sIsHp]sG++-p^++-vX-vYp^++-vX-vYp^tItHp]+++-vX-vYp^++-vX-vYp^+++-vZvYp^sIsH++-vX-vYp^++-vYp^tI++-vX-vYp^+++-vZvYp^sI++-vYp^+++-vZvYp^sItIsHtHp]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨31,31⟩,⟨31,31⟩,⟨23,26⟩⟩ : Rectangle) (by decide +kernel)
              · exact Plan.sound (Plan.unpack "++-p\\-v^v]+-v\\-p^-v]p]++-p\\-v^+-p\\-v^+-v^sIsHv]+-v\\-p^+-v\\-p^+-p^sIsH-v]p]sG++-p\\-v^+-p\\-v^+-v^tItHv]+-v\\-p^+-v\\-p^+-p^tItH-v]p]++-p\\-v^+-v^+-v^sIsH+-p\\-v^+-v^tI+-v^+-v^sI+-v^+-v^sItIsHtHv]+-v\\-p^+-p^+-p^sIsH+-v\\-p^+-p^tI+-p^+-p^sI+-p^+-p^sItIsHtH-v]p]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨27,30⟩,⟨31,31⟩,⟨31,31⟩,⟨27,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region09 : Classified (⟨⟨0,4⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 1 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,1⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 1 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,1⟩,⟨0,1⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 0 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++-u^u]u[uWuO++++-q^q]q[qW+++++*qT-qUqS-u^u]u[uW++++*uT-uUuS-q^q]q[++++-qZqYu\\-u]u[+++-uZuYq\\-q]+-u\\-q\\-u]-q]u[q[uWqWuOqO+++++-u^u]u[uWuO++++-q^q]q[qW++++-u^u]u[uW+++-q^q]q[++++-qZqY-u^u]u[+++-uZuY-q^q]++-u\\q\\-u]-q]u[q[uWqWuOqOsA") (⟨⟨0,0⟩,⟨0,1⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++-qBqA-qC-qGu^u]u[uWuO++++++-uBuA-uC-uGq^q]q[qW++++-u^u]u[uW+++-q^q]q[+++-u^u]u[++-q^q]++-u\\q\\*-q\\-u^u]*-u\\-q^-u]q]u[q[uWqWuOqO++++++++-qT-qUqSu^u]u[uW+++++-uT-uUuSq^q]q[+++-u^u]u[++-q^q]++-q\\-u^u]+-u\\-q^-u]q]u[q[uWqWuOqOsA") (⟨⟨1,1⟩,⟨0,1⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++-u^u]u[uWuO++++-q^q]q[qW++++-u^u]u[uW+++-q^q]q[++++-qZ+-qZsCqY-u^u]u[+++-uZ+-uZsCuY-q^q]++-u\\q\\-u]-q]u[q[uWqWuOqO++++++++-qUqS++-qUqSsCu^u]u[uW+++++-uUuS++-uUuSsCq^q]q[+++-u^u]u[++-q^q]++-q\\-u^u]+-u\\-q^-u]q]u[q[uWqWuOqOtA") (⟨⟨0,1⟩,⟨2,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++-qP-qQ-qS+-qQ-qStCu^u]u[uW++++-uP-uQ-uS+-uQ-uStCq^q]q[+++-u^u]u[++-q^q]++-q\\-u^u]+-u\\-q^-u]q]u[q[uWqWuOqO+++++++++-qVqUqS+tCu^u]u[uW++++++-uVuUuS+tCq^q]q[+++-u^u]u[++-q^q]++-q\\-u^u]+-u\\-q^-u]q]u[q[uWqWuOqOsA+++++++-u^u]u[++-q^q]++-q\\-u^u]+-u\\-q^-u]q]u[q[uWqWuOqOsB") (⟨⟨2,4⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region10 : Classified (⟨⟨0,4⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 1 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,1⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 0 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,0⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .q 14 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++**sF-qA-qC-qGu^u]++*-qA-qC-qGu^+*-qA-qC-qGu^++++**qNqMqKqGu^sIsHu]sGu[uWuO") (⟨⟨0,0⟩,⟨5,9⟩,⟨31,31⟩,⟨0,14⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "++++**sF-uA-uC-uGq^q]++*-uA-uC-uGq^+*-uA-uC-uGq^++++**uNuMuKuGq^sIsHq]sGq[qW++++-u^u]++-u^+-u^+-u^sIsHu]sGu[uW+++-q^q]++-q^+-q^+-q^sIsHq]sGq[++++-qZqY-u^u]+++-qZqY-u^++-qZqY-u^+-u^sIsHu]sGu[+++-uZuY-q^q]+++-uZuY-q^++-uZuY-q^+-q^sIsHq]sG++-u\\q\\-u]-q]++-u\\q\\++-u\\q\\++-u\\q\\sIsH--*-q\\-u^sIsHu]--*-u\\-q^sIsH-u]q]sGu[q[uWqWuO") (⟨⟨0,0⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "++++++++-qUqSu^u]+++++-qVqUqSu^+sHu]sGu[uW+++++-uUuSq^q]+++++-uVuUuSq^+sHq]sGq[+++-u^u]++-u^+-u^+*-qX-qYu^sIsHu]sGu[++-q^q]++-q^+-q^+*-uX-uYq^sIsHq]sG++-q\\-u^u]+-u\\-q^-u]q]++-q\\-u^+-q\\-u^+-q\\-u^sIsHu]+-u\\-q^+-u\\-q^+-u\\-q^sIsH-u]q]sGu[q[uWqWuOqO") (⟨⟨1,1⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++-u^u]++-u^+-+-qXtC-qYu^++-qX+-qXtC-qYu^sIsHu]sGu[++-q^q]++-q^+-+-uXtC-uYq^++-uX+-uXtC-uYq^sIsHq]sG++-q\\-u^u]+-u\\-q^-u]q]++-q\\-u^+-q\\-u^+-u^sIsHu]+-u\\-q^+-u\\-q^+-q^sIsH-u]q]sGu[q[uWqWuOqO") (⟨⟨2,4⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region11 : Classified (⟨⟨5,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 1 (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨0,1⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 0 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++-qQ-qSu^u]++++-qRqQ-qSu^+++*qT-qUqSu^+tItHu]tGu[uW++++-uQ-uSq^q]++++-uRuQ-uSq^+++*uT-uUuSq^+tItHq]tGq[+++-u^u]++-u^+-u^++-qX-qYu^tItHu]tGu[++-q^q]++-q^+-q^++-uX-uYq^tItHq]tG++-q\\-u^u]+-u\\-q^-u]q]++-q\\-u^+-q\\-u^+*q\\-u^tItHu]+-u\\-q^+-u\\-q^+*u\\-q^tItH-u]q]tGu[q[uWqWuOqO") (⟨⟨5,9⟩,⟨0,0⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++-u^u]++-u^+-u^++-qYu^tItHu]tGu[++-q^q]++-q^+-q^++-uYq^tItHq]tG++-q\\-u^u]+-u\\-q^-u]q]++-q\\-u^+-q\\-u^+-u^tItHu]+-u\\-q^+-u\\-q^+-q^tItH-u]q]tGu[q[uWqWuOqO") (⟨⟨5,9⟩,⟨1,1⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++-u^u]++-u^++-qX+-qXsC-qYu^+++-qZ+-qZsCqYu^tItHu]tGu[++-q^q]++-q^++-uX+-uXsC-uYq^+++-uZ+-uZsCuYq^tItHq]tG++-q\\-u^u]+-u\\-q^-u]q]++-q\\-u^+-q\\-u^+-u^tItHu]+-u\\-q^+-u\\-q^+-q^tItH-u]q]tGu[q[uWqWuOqO") (⟨⟨5,9⟩,⟨2,4⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .q 14 (by decide +kernel)
    · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨0,14⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .u 14 (by decide +kernel)
      · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨0,14⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨15,30⟩,⟨31,31⟩⟩ : Rectangle) .q 22 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,22⟩,⟨15,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,30⟩,⟨15,30⟩,⟨31,31⟩⟩ : Rectangle) .u 22 (by decide +kernel)
          · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,30⟩,⟨15,22⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
          · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,30⟩,⟨23,30⟩,⟨31,31⟩⟩ : Rectangle) .q 26 (by decide +kernel)
            · exact Plan.sound (Plan.unpack "+++-u^u]++-u^++-qX-qYu^++-qX-qYu^sIsHu]sG++-u^++-qX-qYu^+++-qZqYu^tItHu]+++-qX-qYu^++-qX-qYu^++-qYu^sIsH++-qX-qYu^+++-qZqYu^tI++-qX-qYu^++-qYu^sI+++-qZqYu^+++-qZqYu^sItIsHtHu]sGtGu[") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,26⟩,⟨23,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
            · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨27,30⟩,⟨23,30⟩,⟨31,31⟩⟩ : Rectangle) .u 26 (by decide +kernel)
              · exact Plan.sound (Plan.unpack "++-q^q]++-q^++-uX-uYq^++-uX-uYq^sIsHq]sG++-q^++-uX-uYq^+++-uZuYq^tItHq]+++-uX-uYq^++-uX-uYq^++-uYq^sIsH++-uX-uYq^+++-uZuYq^tI++-uX-uYq^++-uYq^sI+++-uZuYq^+++-uZuYq^sItIsHtHq]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨27,30⟩,⟨23,26⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
              · exact Plan.sound (Plan.unpack "++-q\\-u^u]+-u\\-q^-u]q]++-q\\-u^+-q\\-u^+-u^sIsHu]+-u\\-q^+-u\\-q^+-q^sIsH-u]q]sG++-q\\-u^+-q\\-u^+-u^tItHu]+-u\\-q^+-u\\-q^+-q^tItH-u]q]++-q\\-u^+-q\\-u^+-u^sIsH+-u^+-u^tI+-u^+-u^sI+-u^+-u^sItIsHtHu]+-u\\-q^+-u\\-q^+-q^sIsH+-q^+-q^tI+-q^+-q^sI+-q^+-q^sItIsHtH-u]q]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨27,30⟩,⟨27,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)

private theorem region12 : Classified (⟨⟨0,4⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "++++++++*-q\\v^v]+*-v\\q^*-v^-q^v]q]v[q[vWqWvOqO+++++++++-vZvYq^q]++-v^v]+-q^-v]q]v[q[vWqWvOqOsA+++++++++-qZqYv^v]v[+++-v^v]+-q^-v]q]v[q[vWqWvOqO++++++++-qYv^v]v[+++-vYq^q]++-v^v]+-q^-v]q]v[q[vWqWvOqOsAtA+++++++++-vZ+-vZsCvYq^q]++-v^v]+-q^-v]q]v[q[vWqWvOqO++++++++-qX+-qXsC-qYv^v]v[+++-vX+-vXsC-vYq^q]++-v^v]+-q^-v]q]v[q[vWqWvOqOtAsB") (⟨⟨0,1⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-qZ+-qZtCqYv^v]v[+++-v^v]+-q^-v]q]v[q[vWqWvOqO++++++++-qX+-qXtC-qYv^v]v[+++-vX+-vXtC-vYq^q]++-v^v]+-q^-v]q]v[q[vWqWvOqOsA++++++++-qX+-qXsC+-tD-qX-sCtC-qYv^v]v[+++-vX+-sD-vXsC+-vX-sCtC-vYq^q]++-q\\-v^v]+-v\\-q^-v]q]v[q[vWqWvOqOsB") (⟨⟨2,4⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,1⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 0 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++++++*qZqYv^+++-qZqYv^sIsHv]sGv[++++-vZvYq^q]++++-vZvYq^++*-vZvYq^++-vX-vYq^sIsHq]sG++-v^v]+-q^-v]q]++-v^+-v^+-v^sIsHv]+-q^+-q^+-q^sIsH-v]q]sGv[q[vWqWvOqO") (⟨⟨0,0⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++++++-vUvSq^sIsHq]sGq[++++-qX-qYv^v]+++-qX-qYv^++-qX-qYv^+-v^sIsHv]sGv[+++-vX-vYq^q]+++-vX-vYq^+-q^+-q^sIsHq]sG++-v^v]+-q^-v]q]++-v^+-q\\-v^+-q\\-v^sIsHv]+-q^+-v\\-q^+-v\\-q^sIsH-v]q]sGv[q[vWqWvOqO") (⟨⟨1,1⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "++++++++++++-qVqUqS++-qUqStCv^sIsHv]sGv[vW++++++++-vRvQ-vS++-vR+-vRtDvQ-vStCq^sIsHq]sGq[++++-qX-tC-qYv^v]++-v^+-v^+-v^sIsHv]sGv[++-q^q]++-q^+-q^+-q^sIsHq]sG++-q\\-v^v]+-v\\-q^-v]q]++-q\\-v^+-q\\-v^+-q\\-v^sIsHv]+-v\\-q^+-v\\-q^+-v\\-q^sIsH-v]q]sGv[q[vWqWvOqO") (⟨⟨2,4⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region13 : Classified (⟨⟨5,9⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨0,4⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 1 (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨0,1⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 0 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-qZqYv^v]++++-qZqYv^++*-qZqYv^++-qX-qYv^tItHv]tGv[++++++*vZvYq^+++-vZvYq^tItHq]tG++-v^v]+-q^-v]q]++-v^+-v^+-v^tItHv]+-q^+-q^+-q^tItH-v]q]tGv[q[vWqWvOqO") (⟨⟨5,9⟩,⟨0,0⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++++-qUqSv^tItHv]tGv[vW+++++-qX-qYv^v]+++-qX-qYv^+-v^+-v^tItHv]tGv[+++-vX-vYq^q]+++-vX-vYq^++-vX-vYq^+-q^tItHq]tG++-v^v]+-q^-v]q]++-v^+-q\\-v^+-q\\-v^tItHv]+-q^+-v\\-q^+-v\\-q^tItH-v]q]tGv[q[vWqWvOqO") (⟨⟨5,9⟩,⟨1,1⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++++++-qRqQ-qS++-qR+-qRsDqQ-qSsCv^tItHv]tGv[vW+++++++++-vVvUvS++-vUvSsCq^tItHq]tGq[+++-v^v]++-v^+-v^+-v^tItHv]tGv[+++-vX-sC-vYq^q]++-q^+-q^+-q^tItHq]tG++-q\\-v^v]+-v\\-q^-v]q]++-q\\-v^+-q\\-v^+-q\\-v^tItHv]+-v\\-q^+-v\\-q^+-v\\-q^tItH-v]q]tGv[q[vWqWvOqO") (⟨⟨5,9⟩,⟨2,4⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region14 : Classified (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .q 14 (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++++++++-qBqA-qC-qGv^sItIsHtHv]sGtGv[vWvO") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨0,14⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .v 14 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "++++++++++++-vBvA-vC-vGq^sItIsHtHq]sGtGq[qW") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨31,31⟩,⟨0,14⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,30⟩,⟨31,31⟩,⟨15,30⟩⟩ : Rectangle) .q 22 (by decide +kernel)
      · exact Plan.sound (Plan.unpack "+++++++++-qUqSv^sIsHv]sG++++++-qR+-qRsFqQ-qSv^tItHv]++++++-qUqSv^sIsH+++-qQ-qSv^tI++++-qVqUqSv^+++-qT-qUqSv^sI++-qP-qQ-qSv^+-v^sItIsHtHv]sGtGv[vW") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨15,22⟩,⟨31,31⟩,⟨15,30⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,30⟩,⟨31,31⟩,⟨15,30⟩⟩ : Rectangle) .v 22 (by decide +kernel)
        · exact Plan.sound (Plan.unpack "++++++++-vR+-vRtFvQ-vSq^sIsHq]sG++++++-vUvSq^tItHq]+++++-vQ-vSq^sIsH++++-vUvSq^tI++++-vVvUvSq^++-vP-vQ-vSq^sI+++-vT-vUvSq^+-q^sItIsHtHq]sGtGq[") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,30⟩,⟨31,31⟩,⟨15,22⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,30⟩,⟨31,31⟩,⟨23,30⟩⟩ : Rectangle) .q 26 (by decide +kernel)
          · exact Plan.sound (Plan.unpack "+++-v^v]++-v^+-v^+-v^sIsHv]sG++-v^+-v^+-v^tItHv]++-v^+-v^+-v^sIsH+-v^+-v^tI+-v^+-v^sI+-v^+-v^sItIsHtHv]sGtGv[") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨23,26⟩,⟨31,31⟩,⟨23,30⟩⟩ : Rectangle) (by decide +kernel)
          · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨27,30⟩,⟨31,31⟩,⟨23,30⟩⟩ : Rectangle) .v 26 (by decide +kernel)
            · exact Plan.sound (Plan.unpack "++-q^q]++-q^+-q^+-q^sIsHq]sG++-q^+-q^+-q^tItHq]++-q^+-q^+-q^sIsH+-q^+-q^tI+-q^+-q^sI+-q^+-q^sItIsHtHq]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨27,30⟩,⟨31,31⟩,⟨23,26⟩⟩ : Rectangle) (by decide +kernel)
            · exact Plan.sound (Plan.unpack "++-q\\-v^v]+-v\\-q^-v]q]++-q\\-v^+-q\\-v^+-q\\-v^sIsHv]+-v\\-q^+-v\\-q^+-v\\-q^sIsH-v]q]sG++-q\\-v^+-q\\-v^+-q\\-v^tItHv]+-v\\-q^+-v\\-q^+-v\\-q^tItH-v]q]++++++*v\\q\\sItIsHtH+-q\\-v^+-q\\-v^+-q\\-v^sIsH+-q\\-v^+-q\\-v^tI+-q\\-v^+-q\\-v^sI+-q\\-v^+-q\\-v^sItIsHtHv]+-v\\-q^+-v\\-q^+-v\\-q^sIsH+-v\\-q^+-v\\-q^tI+-v\\-q^+-v\\-q^sI+-v\\-q^+-v\\-q^sItIsHtH-v]q]sGtG") (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨27,30⟩,⟨31,31⟩,⟨27,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region15 : Classified (⟨⟨0,4⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨0,4⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,4⟩,⟨0,4⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) .t 1 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++*u\\v^v]++*v\\u^+-v^-u^v]u]v[u[vWuWvOuO+++++++++-v\\u^+-v^-u^v]u]v[u[vWuWvOuOsA+++++++++-u\\v^v]++-v^-u^v]u]v[u[vWuWvOuO+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]v[u[vWuWvOuOsAtA+++++++++-v\\u^+-v^-u^v]u]v[u[vWuWvOuO+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]v[u[vWuWvOuOtAsB") (⟨⟨0,1⟩,⟨0,4⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-u\\v^v]++-v^-u^v]u]v[u[vWuWvOuO+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]v[u[vWuWvOuOsA+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]v[u[vWuWvOuOsB") (⟨⟨2,4⟩,⟨0,4⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · exact Plan.sound (Plan.unpack "+++++++++-v\\u^+-v^-u^v]u]+++-v\\u^++-v\\u^++-v\\u^sIsH+-v^-u^+-v^-u^+-v^-u^sIsHv]u]sGv[u[vWuWvOuO+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]+++-u\\v^++-u\\v^++-u\\v^sIsHv]++-v\\u^++-v\\u^++-v\\u^sIsH+-v^-u^+-v^-u^+-v^-u^sIsHv]u]sGv[u[vWuWvOuOtA+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]+++-u\\v^++-u\\v^++-u\\v^sIsHv]++-v\\u^++-v\\u^++-v\\u^sIsH+-v^-u^+-v^-u^+-v^-u^sIsHv]u]sGv[u[vWuWvOuOtB") (⟨⟨0,4⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)

private theorem region16 : Classified (⟨⟨5,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle).box := by
  apply rectangle_partition (⟨⟨5,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) .s 4 (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨0,4⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) .s 1 (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-u\\v^v]++-v^-u^v]u]+++-u\\v^++-u\\v^++-u\\v^tItHv]++-v^-u^+-v^-u^+-v^-u^tItHv]u]tGv[u[vWuWvOuO+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]+++-u\\v^++-u\\v^++-u\\v^tItHv]++-v\\u^++-v\\u^++-v\\u^tItH+-v^-u^+-v^-u^+-v^-u^tItHv]u]tGv[u[vWuWvOuOsA") (⟨⟨5,9⟩,⟨0,1⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · exact Plan.sound (Plan.unpack "+++++++++-u\\v^v]++-v\\u^+-v^-u^v]u]+++-u\\v^++-u\\v^++-u\\v^tItHv]++-v\\u^++-v\\u^++-v\\u^tItH+-v^-u^+-v^-u^+-v^-u^tItHv]u]tGv[u[vWuWvOuO") (⟨⟨5,9⟩,⟨2,4⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) .u 14 (by decide +kernel)
    · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,14⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨15,30⟩,⟨0,30⟩⟩ : Rectangle) .v 14 (by decide +kernel)
      · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨15,30⟩,⟨0,14⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨15,30⟩,⟨15,30⟩⟩ : Rectangle) .u 22 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨15,22⟩,⟨15,30⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨23,30⟩,⟨15,30⟩⟩ : Rectangle) .v 22 (by decide +kernel)
          · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨23,30⟩,⟨15,22⟩⟩ : Rectangle) (by decide +kernel)
          · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨23,30⟩,⟨23,30⟩⟩ : Rectangle) .u 26 (by decide +kernel)
            · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨23,26⟩,⟨23,30⟩⟩ : Rectangle) (by decide +kernel)
            · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨27,30⟩,⟨23,30⟩⟩ : Rectangle) .v 26 (by decide +kernel)
              · exact Plan.sound Plan.positive (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨27,30⟩,⟨23,26⟩⟩ : Rectangle) (by decide +kernel)
              · apply rectangle_partition (⟨⟨5,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨27,30⟩,⟨27,30⟩⟩ : Rectangle) .t 6 (by decide +kernel)
                · exact Plan.sound (Plan.unpack "+++-u\\v^v]++-v\\u^+-v^-u^v]u]+++-u\\v^++-u\\v^++-u\\v^sIsHv]++-v\\u^++-v\\u^++-v\\u^sIsH+-v^-u^+-v^-u^+-v^-u^sIsHv]u]sG") (⟨⟨5,6⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨27,30⟩,⟨27,30⟩⟩ : Rectangle) (by decide +kernel)
                · exact Plan.sound (Plan.unpack "+++-u\\v^++-u\\v^++-u\\v^tItHv]++-v\\u^++-v\\u^++-v\\u^tItH+-v^-u^+-v^-u^+-v^-u^tItHv]u]+++-u\\v^++-u\\v^++-u\\v^sIsH++-u\\v^++-u\\v^tI++-u\\v^++-u\\v^sI++-u\\v^++-u\\v^sItIsHtHv]++-v\\u^++-v\\u^++-v\\u^sIsH++-v\\u^++-v\\u^tI++-v\\u^++-v\\u^sI++-v\\u^++-v\\u^sItIsHtH+-v^-u^+-v^-u^+-v^-u^sIsH+-v^-u^+-v^-u^tI+-v^-u^+-v^-u^sI+-v^-u^+-v^-u^sItIsHtHv]u]sG") (⟨⟨7,9⟩,⟨5,9⟩,⟨31,31⟩,⟨31,31⟩,⟨27,30⟩,⟨27,30⟩⟩ : Rectangle) (by decide +kernel)

theorem classified_root : Classified rootBox := by
  have hr : rootBox = (⟨⟨0,9⟩,⟨0,9⟩,⟨0,31⟩,⟨0,31⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle).box := by funext i; cases i <;> rfl
  rw [hr]
  apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,31⟩,⟨0,31⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .p 30 (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,31⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .q 30 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .u 30 (by decide +kernel)
      · exact Plan.sound Plan.positive (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨0,30⟩,⟨0,31⟩⟩ : Rectangle) (by decide +kernel)
      · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨0,31⟩⟩ : Rectangle) .v 30 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) .t 4 (by decide +kernel)
          · exact region01
          · exact region02
    · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .u 30 (by decide +kernel)
      · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨0,31⟩⟩ : Rectangle) .v 30 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 4 (by decide +kernel)
          · exact region03
          · apply rectangle_partition (⟨⟨5,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 4 (by decide +kernel)
            · exact region04
            · exact region05
      · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,31⟩⟩ : Rectangle) .v 30 (by decide +kernel)
        · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 4 (by decide +kernel)
          · apply rectangle_partition (⟨⟨0,4⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 4 (by decide +kernel)
            · exact region06
            · exact region07
          · exact region08
        · exact Plan.sound Plan.negative (⟨⟨0,9⟩,⟨0,9⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
  · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,31⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .q 30 (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .u 30 (by decide +kernel)
      · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨0,31⟩⟩ : Rectangle) .v 30 (by decide +kernel)
        · exact Plan.sound Plan.positive (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) (by decide +kernel)
        · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .t 4 (by decide +kernel)
          · apply rectangle_partition (⟨⟨0,4⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) .s 4 (by decide +kernel)
            · exact region09
            · exact region10
          · exact region11
      · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,31⟩⟩ : Rectangle) .v 30 (by decide +kernel)
        · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .t 4 (by decide +kernel)
          · exact region12
          · apply rectangle_partition (⟨⟨5,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨0,30⟩⟩ : Rectangle) .s 4 (by decide +kernel)
            · exact region13
            · exact region14
        · exact Plan.sound Plan.negative (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
    · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,31⟩,⟨0,31⟩⟩ : Rectangle) .u 30 (by decide +kernel)
      · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,31⟩⟩ : Rectangle) .v 30 (by decide +kernel)
        · apply rectangle_partition (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨0,30⟩⟩ : Rectangle) .t 4 (by decide +kernel)
          · exact region15
          · exact region16
        · exact Plan.sound Plan.negative (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨0,30⟩,⟨31,31⟩⟩ : Rectangle) (by decide +kernel)
      · exact Plan.sound Plan.negative (⟨⟨0,9⟩,⟨0,9⟩,⟨31,31⟩,⟨31,31⟩,⟨31,31⟩,⟨0,31⟩⟩ : Rectangle) (by decide +kernel)

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.classified_root
