import LawtonPhysicalGap
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exponential convergence and the canonical epsilon conclusion for torus-nonvanishing input. -/

open MeasureTheory Complex MvPolynomial Filter Topology

namespace MultivariableMahlerMeasure.Quantitative

variable {n : ℕ}

private theorem torus_bounds (P : MvPolynomial (Fin n) ℂ)
    (nonvanishing : ∀ z : Fin n → ℂ, (∀ j, ‖z j‖=1) → eval z P ≠ 0) :
    ∃ a b : ℝ, 0<a ∧ a≤b ∧
      ∀ z : Fin n → ℂ, (∀ j, ‖z j‖=1) → ‖eval z P‖^2 ∈ Set.Icc a b := by
  let S : Set (Fin n → ℂ) := Set.univ.pi (fun _ => Metric.sphere 0 1)
  have hs : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have mem (z : Fin n → ℂ) : z ∈ S ↔ ∀ j, ‖z j‖=1 := by
    simp [S,Set.mem_pi]
  have hn : S.Nonempty := ⟨1, (mem 1).mpr (by simp)⟩
  let f (z : Fin n → ℂ) := ‖eval z P‖^2
  have hc : Continuous f := P.continuous_eval.norm.pow 2
  obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hn hc.continuousOn
  obtain ⟨w,hw,hmax⟩ := hs.exists_isMaxOn hn hc.continuousOn
  exact ⟨f z,f w,sq_pos_of_pos (norm_pos_iff.mpr (nonvanishing z ((mem z).mp hz))),
    isMinOn_iff.mp hmin _ hw,fun x hx =>
      ⟨isMinOn_iff.mp hmin _ ((mem x).mpr hx),isMaxOn_iff.mp hmax _ ((mem x).mpr hx)⟩⟩

theorem nonvanishing_exponential (P : MvPolynomial (Fin n) ℂ)
    (nonvanishing : ∀ z : Fin n → ℂ, (∀ j, ‖z j‖=1) → eval z P ≠ 0) :
    ∃ C ρ : ℝ, 0<C ∧ 0≤ρ ∧ ρ<1 ∧ ∀ k : ℕ, ∀ r : Fin n → ℤ,
      HasNoShortRelation (k*P.totalDegree) r →
      |univariateSpecLogMahler P r - logMahlerMeasure P| ≤ C*ρ^(k+1) := by
  obtain ⟨a,b,ha,hab,bounds⟩ := torus_bounds P nonvanishing
  have den : 0<b+a := by linarith
  let ρ := (b-a)/(b+a)
  have hr : ρ<1 := (div_lt_one den).mpr (by linarith)
  refine ⟨(1-ρ)⁻¹,ρ,inv_pos.mpr (sub_pos.mpr hr),div_nonneg (sub_nonneg.mpr hab) den.le,hr,?_⟩
  intro k r h
  simpa [div_eq_mul_inv,ρ,mul_comm] using original_log_gap P (totalDegree_width P) ha bounds r h

theorem original_nonvanishing_limit (P : MvPolynomial (Fin n) ℂ)
    (nonvanishing : ∀ z : Fin n → ℂ, (∀ j, ‖z j‖=1) → eval z P ≠ 0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ B : ℕ, ∀ r : Fin n → ℤ, HasNoShortRelation B r →
      |univariateSpecLogMahler P r - logMahlerMeasure P| < ε := by
  obtain ⟨C,ρ,_,hr0,hr,uniform⟩ := nonvanishing_exponential P nonvanishing
  have lim : Tendsto (fun k : ℕ => C*ρ^(k+1)) atTop (𝓝 0) := by
    simpa [pow_succ,mul_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const ρ).const_mul C
  obtain ⟨k,hk⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨k*P.totalDegree,fun r h => (uniform k r h).trans_lt hk⟩

theorem source_limit_type : (type_of% @lawton_multivariable_mahler_measure_limit) =
    (∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ), P ≠ 0 → ∀ ε : ℝ, 0<ε →
      ∃ B : ℕ, ∀ r : Fin n → ℤ, HasNoShortRelation B r →
        |univariateSpecLogMahler P r - logMahlerMeasure P| < ε) := rfl

#print axioms MultivariableMahlerMeasure.Quantitative.nonvanishing_exponential
#print axioms MultivariableMahlerMeasure.Quantitative.original_nonvanishing_limit
#print axioms MultivariableMahlerMeasure.Quantitative.source_limit_type

end MultivariableMahlerMeasure.Quantitative
