import MoserWormPolygonalTests
import MoserWormCircleInball
import Mathlib.Analysis.Convex.Combination

/-! A rational U-shaped worm forces its four corner points and an inscribed disk. -/

set_option pp.fullNames true

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests Set Metric

def squareWord : Word 6 := ![![26,26],![36,26],![46,26],![46,36],![46,46],![36,46],![26,46]]

theorem square_admissible : admissible 6 squareWord := by decide

noncomputable def corner (b : Fin 2 → Bool) : Plane :=
  WithLp.toLp 2 (fun i => if b i then (1/6:ℝ) else -(1/6))

noncomputable def corners : Finset Plane := by
  classical
  exact Finset.univ.image corner

theorem corners_card : corners.card ≤ 4 := Finset.card_image_le.trans (by simp)

private theorem admissible_genuine {m : ℕ} (hm : 0 < m) (a : Word m) (ha : admissible m a) :
    ∃ w ∈ Worms, (pointCloud a : Set Plane) ⊆ w := by
  classical
  apply (genuine (A:=pointCloud a) hm ?_).2
  rw [rationalTests,Finset.mem_image]
  refine ⟨a, ?_,rfl⟩
  simpa only [words,Finset.mem_filter,Finset.mem_univ,true_and] using ha

theorem corners_genuine : ∃ w ∈ Worms, (corners : Set Plane) ⊆ w := by
  classical
  obtain ⟨w,hw,hs⟩ := admissible_genuine (by decide) squareWord square_admissible
  refine ⟨w,hw,fun z hz => hs ?_⟩
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hz
  let k : Fin 7 := if b 0 then (if b 1 then 4 else 2) else (if b 1 then 6 else 0)
  apply Finset.mem_image.mpr
  refine ⟨k,Finset.mem_univ _,?_⟩
  have coord (i : Fin 2) : squareWord k i = if b i then 46 else 26 := by
    fin_cases i
    · change squareWord k 0 = if b 0 then 46 else 26
      cases hb : b 0 <;> cases hc : b 1 <;> simp only [k,hb,hc,Bool.false_eq_true,↓reduceIte] <;> rfl
    · change squareWord k 1 = if b 1 then 46 else 26
      cases hb : b 0 <;> cases hc : b 1 <;> simp only [k,hb,hc,Bool.false_eq_true,↓reduceIte] <;> rfl
  ext i
  change scale 6 * (decode (squareWord k i) : ℝ) = if b i then 1/6 else -(1/6)
  rw [coord]
  cases h : b i <;> norm_num [scale,decode]

theorem square_inball {X : Set Plane} (hX : Convex ℝ X) (hc : (corners : Set Plane) ⊆ X) :
    closedBall 0 radius ⊆ X := by
  classical
  let E := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  let t (_ : Fin 2) := ({-(1/6),1/6} : Set ℝ)
  have hs : (univ : Set (Fin 2)).pi t ⊆ E ⁻¹' X := by
    intro z hz
    let b (i : Fin 2) : Bool := decide (z i = 1/6)
    have he (i : Fin 2) : z i = if b i then (1/6:ℝ) else -(1/6) := by
      have hi := hz i (Set.mem_univ _)
      change z i = -(1/6:ℝ) ∨ z i = 1/6 at hi
      rcases hi with h | h <;> simp [b,h]
    have hh : E z = corner b := by ext i; exact he i
    change E z ∈ X
    rw [hh]
    exact hc (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
  have hull := convexHull_min hs (hX.linear_preimage E.toLinearMap)
  rw [convexHull_pi] at hull
  intro z hz
  apply hull (a := z.ofLp)
  intro i _
  change z i ∈ convexHull ℝ ({-(1/6),1/6} : Set ℝ)
  rw [convexHull_pair,segment_eq_Icc (by norm_num)]
  have h := PiLp.norm_apply_le z i
  rw [Real.norm_eq_abs] at h
  rw [mem_closedBall,dist_zero_right] at hz
  have hr : radius ≤ 1/6 := by
    unfold radius
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  exact abs_le.mp (h.trans (hz.trans hr))

theorem passes_inball {X : Set Plane} (hX : Convex ℝ X) (hs : Fits (corners : Set Plane) X) :
    ∃ c, closedBall c radius ⊆ X := by
  obtain ⟨e,v,he,hs⟩ := hs
  apply forced_inball hX
  refine ⟨e,v,he,?_⟩
  have hconv : Convex ℝ ((fun y => e y + v) '' X) := by
    have hh := (hX.linear_image e.toLinearMap).translate v
    rw [Set.image_image] at hh
    change Convex ℝ ((fun y => v + e y) '' X) at hh
    simpa only [add_comm v] using hh
  exact (sphere_subset_closedBall.trans (square_inball hconv hs))

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.corners_genuine
#print axioms MoserWorm.RationalTests.passes_inball
