import SpectralFiniteUniformHoles

/-! # A uniform uncovered ball in every packing window -/

namespace NowhereDenseSpectralSet.Packings
open Metric MeasureTheory Set
open scoped ENNReal

/-- The size of the hole is uniform over every a.e. packing and every window center. -/
theorem packing_hole {d : ℕ} {Ω : Set (Space d)} (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hd : IsNowhereDense Ω) (positive : 0 < volume Ω)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ T : Set (Space d), Packs Ω T → ∀ z : Space d,
      ∃ w : Space d, ball w δ ⊆ ball z r \ ⋃ t ∈ T, translateSet Ω t := by
  obtain ⟨R,small⟩ := (isBounded_iff_subset_ball (0:Space d)).mp hb
  obtain ⟨M,centers⟩ := finite_centers hm positive (L:=r+R) small
  obtain ⟨δ,hδ,le,holes⟩ := finite_uniform_holes hb hd M r hr
  refine ⟨δ,hδ,le,fun T hp z ↦ ?_⟩
  obtain ⟨F,Fset,card⟩ := centers T hp z
  obtain ⟨w,incl⟩ := holes z F card
  refine ⟨w,fun x hx ↦ ⟨(incl hx).1,?_⟩⟩
  intro covered
  obtain ⟨t,ht,xt⟩ := mem_iUnion₂.mp covered
  have xr := mem_ball.mp (incl hx).1
  have off : dist x t < R := by
    have h := mem_ball.mp (small xt)
    simpa only [dist_zero_right,dist_eq_norm,sub_zero] using h
  have near : t ∈ closedBall z (r+R) := by
    apply mem_closedBall.mpr
    have h := dist_triangle t x z
    rw [dist_comm t x] at h
    linarith
  have mem : t ∈ (F:Set (Space d)) := Fset.symm ▸ (show t ∈ T ∩ closedBall z (r+R) from ⟨ht,near⟩)
  exact (incl hx).2 (mem_iUnion₂.mpr ⟨t,mem,xt⟩)

/-- Each ball of fixed radius loses a fixed positive amount of volume in every packing. -/
theorem uniform_volume_deficit {d : ℕ} {Ω : Set (Space d)} (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hd : IsNowhereDense Ω) (positive : 0 < volume Ω)
    (r : ℝ) (hr : 0 < r) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ T : Set (Space d), Packs Ω T → ∀ z : Space d,
      η ≤ volume (ball z r \ ⋃ t ∈ T, translateSet Ω t) := by
  obtain ⟨δ,hδ,_,holes⟩ := packing_hole hb hm hd positive r hr
  refine ⟨volume (ball (0:Space d) δ),measure_ball_pos volume _ hδ,fun T hp z ↦ ?_⟩
  obtain ⟨w,sub⟩ := holes T hp z
  rw [← Measure.addHaar_ball_center volume w]
  exact measure_mono sub

/-- A bounded measurable translational tile of positive volume has somewhere-dense closure. -/
theorem not_tile {d : ℕ} {Ω : Set (Space d)} (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hd : IsNowhereDense Ω) (positive : 0 < volume Ω) :
    ¬ tilesByTranslation Ω := by
  rintro ⟨T,_,cover,pack⟩
  obtain ⟨η,heta,all⟩ := uniform_volume_deficit hb hm hd positive 1 one_pos
  have h := all T pack 0
  have le : η ≤ volume (univ \ ⋃ t ∈ T, translateSet Ω t) :=
    h.trans (measure_mono (sdiff_subset_sdiff_left (subset_univ _)))
  rw [cover] at le
  exact heta.not_ge le

/-- Negation of the planar tile premise in the proposed reduction of KLM Problem 7.1. -/
theorem no_planar_tile :
    ¬ ∃ Ω : Set (Fin 2 → ℝ), Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧
      IsNowhereDense Ω ∧ 0 < volume Ω ∧ tilesByTranslation Ω := by
  rintro ⟨Ω,hb,hm,hd,hp,ht⟩
  exact not_tile hb hm hd hp ht

/-- Every witness to the literal spectral-existence question would be a spectral nontile. -/
theorem original_iff :
    (type_of% @NowhereDenseSpectralSet.exists_nowhereDense_spectralSet) ↔
      ∃ d : ℕ, 2 ≤ d ∧ ∃ Ω : Set (Fin d → ℝ), Bornology.IsBounded Ω ∧
        MeasurableSet Ω ∧ IsNowhereDense Ω ∧ 0 < volume Ω ∧ isSpectral Ω ∧
        ¬ tilesByTranslation Ω := by
  constructor
  · rintro ⟨d,hd,Ω,hb,hm,hn,hp,hs⟩
    exact ⟨d,hd,Ω,hb,hm,hn,hp,hs,not_tile hb hm hn hp⟩
  · rintro ⟨d,hd,Ω,hb,hm,hn,hp,hs,_⟩
    exact ⟨d,hd,Ω,hb,hm,hn,hp,hs⟩

end NowhereDenseSpectralSet.Packings

#print axioms NowhereDenseSpectralSet.Packings.packing_hole
#print axioms NowhereDenseSpectralSet.Packings.uniform_volume_deficit
#print axioms NowhereDenseSpectralSet.Packings.not_tile
#print axioms NowhereDenseSpectralSet.Packings.no_planar_tile
#print axioms NowhereDenseSpectralSet.Packings.original_iff
