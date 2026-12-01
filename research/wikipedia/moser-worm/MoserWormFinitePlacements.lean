import MoserWormSquareTest

/-! Finite planar configurations of directly moved rational point clouds. -/

set_option pp.fullNames true

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests Set

abbrev TestIndex (m : ℕ) := Option {a : Word m // a ∈ words m}

noncomputable def template {m : ℕ} : TestIndex m → Finset Plane
  | none => corners
  | some a => pointCloud a.val

theorem template_genuine {m : ℕ} (hm : 0 < m) (j : TestIndex m) :
    ∃ w ∈ Worms, (template j : Set Plane) ⊆ w := by
  cases j with
  | none => exact corners_genuine
  | some a =>
    apply (genuine (A:=pointCloud a.val) hm ?_).2
    classical
    rw [rationalTests, Finset.mem_image]
    exact ⟨a.val,a.property,rfl⟩

abbrev Rigid := {e : Plane ≃ₗᵢ[ℝ] Plane // e.toLinearEquiv.det = 1} × Plane
abbrev Configuration (m : ℕ) := TestIndex m → Rigid

noncomputable def copy {m : ℕ} (p : Configuration m) (j : TestIndex m) : Finset Plane := by
  classical
  exact (template j).image fun z => (p j).1.val.symm (z-(p j).2)

noncomputable def allVertices {m : ℕ} (p : Configuration m) : Finset Plane := by
  classical
  exact Finset.univ.biUnion (copy p)

noncomputable def polygon {m : ℕ} (p : Configuration m) : Set Plane :=
  convexHull ℝ (allVertices p : Set Plane)

theorem polygon_fits {m : ℕ} (p : Configuration m) (j : TestIndex m) :
    Fits (template j : Set Plane) (polygon p) := by
  classical
  refine ⟨(p j).1.val,(p j).2,(p j).1.property,?_⟩
  intro z hz
  refine ⟨(p j).1.val.symm (z-(p j).2), subset_convexHull ℝ _ ?_, by simp⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩

theorem polygon_inside {m : ℕ} (hm : 0 < m) {X : Set Plane} (hX : Convex ℝ X)
    (hw : X ∈ WormCovers) : ∃ p : Configuration m, polygon p ⊆ X := by
  classical
  have fits (j : TestIndex m) : Fits (template j : Set Plane) X := by
    obtain ⟨w, wh, hsub⟩ := template_genuine hm j
    obtain ⟨e,v,hd,h⟩ := hw.2 w wh
    exact ⟨e,v,hd,hsub.trans h⟩
  choose e v he h using fits
  let p : Configuration m := fun j => (⟨e j,he j⟩, v j)
  refine ⟨p,convexHull_min ?_ hX⟩
  intro y hy
  obtain ⟨j,_,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x,hx,hxz⟩ := h j hz
  change e j x + v j = z at hxz
  change (e j).symm (z - v j) ∈ X
  simpa [← hxz] using hx

theorem word_fits {m : ℕ} (p : Configuration m) {A : Finset Plane} (ha : A ∈ rationalTests m) :
    Fits (A : Set Plane) (polygon p) := by
  obtain ⟨a,hword,rfl⟩ := Finset.mem_image.mp ha
  exact polygon_fits p (some ⟨a,hword⟩)

theorem vertex_bound {m : ℕ} (p : Configuration m) :
    (allVertices p).card ≤ (1 + ((2*m^2+1)^2)^(m+1)) * max 4 (m+1) := by
  classical
  have cword : (words m).card ≤ ((2*m^2+1)^2)^(m+1) :=
    (Finset.card_filter_le _ _).trans (by simp [Word,Index])
  have ctest : Fintype.card (TestIndex m) ≤ 1 + ((2*m^2+1)^2)^(m+1) := by
    simpa [TestIndex,add_comm] using Nat.add_le_add_right cword 1
  refine ((Finset.univ : Finset (TestIndex m)).card_biUnion_le_card_mul (copy p) (max 4 (m+1)) ?_).trans ?_
  · intro j _
    apply Finset.card_image_le.trans
    cases j with
    | none => exact corners_card.trans (le_max_left _ _)
    | some a => exact Finset.card_image_le.trans ((by simp : (Finset.univ : Finset (Fin (m+1))).card ≤ m+1).trans (le_max_right _ _))
  · rw [Finset.card_univ]
    exact Nat.mul_le_mul_right _ ctest

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.polygon_inside
#print axioms MoserWorm.RationalTests.vertex_bound
