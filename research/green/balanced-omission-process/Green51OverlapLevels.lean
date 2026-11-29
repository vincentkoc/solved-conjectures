import Green51ScaledLevelMass
import Green51IndependentOmissionMarks
import Green51FiniteOmissionAtoms

/-! # Common probability mass at every fixed number of omissions -/

open scoped Pointwise

open Filter Real Finset
open scoped Topology Classical
namespace Green51BalancedOmissions

theorem overlap_level_limit {X ι : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,DecidableEq (ι n)]
    (U : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) {lam : ℝ}
    (grow : Tendsto (fun n => (U n).card) atTop atTop) (sub : ∀ n x,D n x⊆U n)
    (inc : uniform_inclusions U D lam) (b : ℕ) :
    Tendsto (fun n => ∑ S∈(U n).powersetCard b,min (configuration_mass (D n) S)
      (mark_mass (U n).card S.card (lam/(U n).card))) atTop (𝓝 (lam^b*exp (-lam)/b.factorial)) := by
  apply level_mass_limit U _ grow b (lam^b*exp (-lam))
  intro ε ep
  have ref := (Metric.tendsto_nhds.mp ((mark_scaled_limit b lam).comp grow)) ε ep
  filter_upwards [configuration_errors U D grow sub inc b ep,ref] with n actual hmodel
  intro S hS
  have sz := (Finset.mem_powersetCard.mp hS).2
  rw [mul_min_of_nonneg _ _ (by positivity),sz]
  have actual' := abs_lt.mp (actual S hS)
  rw [Real.dist_eq] at hmodel
  change |((U n).card:ℝ)^b*mark_mass (U n).card b (lam/(U n).card)-_| < ε at hmodel
  have ref' := abs_lt.mp hmodel
  unfold configuration_mass
  apply abs_lt.mpr
  constructor
  · rw [lt_sub_iff_add_lt,lt_min_iff]
    exact ⟨by linarith only [actual'.1],by linarith only [ref'.1]⟩
  · have h := min_le_left (((U n).card:ℝ)^b*event_mean (fun x => D n x=S))
        (((U n).card:ℝ)^b*mark_mass (U n).card b (lam/(U n).card))
    linarith only [h,actual'.2]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.overlap_level_limit
