import ThetaUniformUnitCylinders

/-! Every Borel event on the profinite units admits bounded factorial-cylinder approximants in Haar mean. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHaarEventApproximation
open ThetaProfiniteUnits ThetaPrimeUnitNeighborhoods ThetaPeriodMeans

def flag (A : Set G) := A.indicator (fun _ : G => (1:ℝ))
lemma measurable {A : Set G} (hA : MeasurableSet A) : Measurable (flag A) := measurable_const.indicator hA
lemma integrable {A : Set G} (hA : MeasurableSet A) : Integrable (flag A) haar := (integrable_const _).indicator hA
lemma bounds (A : Set G) (x : G) : 0≤flag A x ∧ flag A x≤1 := by
  by_cases h : x∈A <;> simp [flag,h]

theorem approximate {A : Set G} (hA : MeasurableSet A) {ε : ℝ} (he : 0<ε) :
    ∃ T : ℕ,∃ g : ℕ → ℝ,OnMod T.factorial g ∧ (∀ n,0≤g n ∧ g n≤1) ∧
      (∫ x,|flag A x-cylinder T g x| ∂haar)≤ε := by
  let _ : haar.WeaklyRegular := by unfold haar;infer_instance
  obtain ⟨f,fnear,fi⟩ := (integrable hA).exists_boundedContinuous_integral_sub_le (half_pos he)
  obtain ⟨T,v,hv,H⟩ := ThetaUniformUnitCylinders.approximate f.continuous (half_pos he)
  let g (n : ℕ) := min 1 (max 0 (v n))
  have gb (n : ℕ) : 0≤g n ∧ g n≤1 := ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  refine ⟨T,g,fun n => by simp only [g,hv n],gb,?_⟩
  have clip (a b : ℝ) (h : 0≤a ∧ a≤1) : |a-min 1 (max 0 b)|≤|a-b| := by
    rcases le_total b 0 with hb|hb
    · rw [max_eq_left hb,min_eq_right zero_le_one,sub_zero,abs_of_nonneg h.1,abs_of_nonneg (by linarith : 0≤a-b)];linarith
    · rw [max_eq_right hb]
      rcases le_total 1 b with b'|b'
      · rw [min_eq_left b',abs_of_nonpos (by linarith : a-1≤0),abs_of_nonpos (by linarith : a-b≤0)];linarith
      · rw [min_eq_right b']
  have I : Integrable (fun x => ‖flag A x-f x‖) haar := ((integrable hA).sub fi).norm
  have B : (∫ x,|flag A x-cylinder T g x| ∂haar) ≤ ∫ x,‖flag A x-f x‖+ε/2 ∂haar := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (I.add (integrable_const _))
    apply ae_of_all
    intro x
    apply (clip (flag A x) (cylinder T v x) (bounds A x)).trans
    exact (abs_sub_le _ (f x) _).trans (add_le_add (le_of_eq (Real.norm_eq_abs _).symm) (H x))
  rw [integral_add I (integrable_const _)] at B
  simp at B
  simp only [Real.norm_eq_abs] at fnear
  linarith

#print axioms approximate
end Arxiv.«2501.03234».ThetaHaarEventApproximation
