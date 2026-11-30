import FormalConjectures.Arxiv.«2209.04540».SpectralSetsAndWeakTiling
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Local volume budgets for translational packings -/

namespace NowhereDenseSpectralSet.Packings
open MeasureTheory Metric Set
open scoped ENNReal

abbrev Space (d : ℕ) := Fin d → ℝ

/-- The a.e. nonoverlap condition in the pinned tiling predicate. -/
def Packs {d : ℕ} (Ω T : Set (Space d)) : Prop :=
  ∀ {t u}, t ∈ T → u ∈ T → t ≠ u → volume (translateSet Ω t ∩ translateSet Ω u)=0

private theorem volume_translate {d : ℕ} (Ω : Set (Space d)) (t : Space d) :
    volume (translateSet Ω t)=volume Ω := by
  rw [show translateSet Ω t=(fun x : Space d ↦ x+(-t)) ⁻¹' Ω by ext x;simp [translateSet,sub_eq_add_neg]]
  exact measure_preimage_add_right volume (-t) Ω

/-- The total mass of centers in a ball is bounded by that of the enlarged ball. -/
theorem local_budget {d : ℕ} {Ω T : Set (Space d)} (hm : MeasurableSet Ω) (hp : Packs Ω T)
    {R L : ℝ} (small : Ω ⊆ ball 0 R) (z : Space d) (F : Finset (Space d))
    (inside : (F:Set (Space d)) ⊆ T ∩ closedBall z L) :
    (F.card:ℝ≥0∞)*volume Ω ≤ volume (ball (0:Space d) (L+R)) := by
  classical
  have dis : Set.Pairwise (F : Set (Space d)) (fun a b ↦ AEDisjoint volume (translateSet Ω a) (translateSet Ω b)) :=
    fun _ ha _ hb ne ↦ hp (inside ha).1 (inside hb).1 ne
  have meas (t : Space d) : MeasurableSet (translateSet Ω t) :=
    hm.preimage (measurable_id.sub_const t)
  have mass := measure_biUnion_finset₀ (μ:=volume) dis (fun b _ ↦ (meas b).nullMeasurableSet)
  simp only [volume_translate,Finset.sum_const,nsmul_eq_mul] at mass
  rw [←mass,←Measure.addHaar_ball_center volume z]
  apply measure_mono
  intro x hx
  obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp hx
  have near := mem_closedBall.mp (inside ht).2
  have off : dist x t < R := by
    have h := mem_ball.mp (small hx)
    simpa only [dist_zero_right,dist_eq_norm,sub_zero] using h
  exact mem_ball.mpr ((dist_triangle x t z).trans_lt (by linarith))

/-- Uniformly in the center, only finitely many packing translations occur in a bounded ball. -/
theorem finite_centers {d : ℕ} {Ω : Set (Space d)} (hm : MeasurableSet Ω)
    (positive : 0 < volume Ω) {R L : ℝ} (small : Ω ⊆ ball 0 R) :
    ∃ M : ℕ, ∀ T : Set (Space d), Packs Ω T → ∀ z : Space d, ∃ F : Finset (Space d),
      (F:Set (Space d))=T ∩ closedBall z L ∧ F.card ≤ M := by
  classical
  let V := (volume Ω).toReal
  let B := (volume (ball (0:Space d) (L+R))).toReal
  have vp : 0 < V := ENNReal.toReal_pos positive.ne' ((measure_mono small).trans_lt measure_ball_lt_top).ne
  let M := ⌈B/V⌉₊
  refine ⟨M,fun T hp z ↦ ?_⟩
  have bound (F : Finset (Space d)) (sub : (F:Set (Space d)) ⊆ T ∩ closedBall z L) : F.card ≤ M := by
    have le := ENNReal.toReal_mono measure_ball_lt_top.ne (local_budget hm hp small z F sub)
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at le
    have ratio : (F.card:ℝ) ≤ B/V := (le_div_iff₀ vp).mpr le
    exact_mod_cast ratio.trans (Nat.le_ceil _)
  have fin : (T ∩ closedBall z L).Finite := by
    by_contra! inf
    obtain ⟨F,hF,hc⟩ := inf.exists_subset_card_eq (M+1)
    have := bound F hF
    omega
  exact ⟨fin.toFinset,fin.coe_toFinset,bound _ fin.coe_toFinset.subset⟩

end NowhereDenseSpectralSet.Packings

#print axioms NowhereDenseSpectralSet.Packings.local_budget
#print axioms NowhereDenseSpectralSet.Packings.finite_centers
