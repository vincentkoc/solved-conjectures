import Green51UniformConfigurationErrors

/-! # From scaled atom estimates to the mass of one cardinality level -/

open scoped Pointwise

open Filter Real Finset
open scoped Topology Classical
namespace Green51BalancedOmissions

theorem level_mass_limit {ι : ℕ → Type*} (U : ∀ n,Finset (ι n)) (f : ∀ n,Finset (ι n) → ℝ)
    (grow : Tendsto (fun n => (U n).card) atTop atTop) (b : ℕ) (c : ℝ)
    (he : ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,∀ S∈(U n).powersetCard b,
      |((U n).card:ℝ)^b*f n S-c| < ε) :
    Tendsto (fun n => ∑ S∈(U n).powersetCard b,f n S) atTop (𝓝 (c/b.factorial)) := by
  classical
  let m := fun n => (U n).card
  let A := fun n => (U n).powersetCard b
  let base := fun n => ((m n).choose b:ℝ)/(m n:ℝ)^b*c
  have bc : Tendsto base atTop (𝓝 (c/b.factorial)) := by
    have h : Tendsto base atTop (𝓝 (1/(b.factorial:ℝ)*c)) :=
      ((choose_normalized b).comp grow).mul_const c
    rwa [one_div,inv_mul_eq_div] at h
  have diff : Tendsto (fun n => (∑ S∈A n,f n S)-base n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [he (ε/2) (by positivity),grow.eventually_gt_atTop 0] with n good pos
    have mp : 0 < (m n:ℝ)^b := pow_pos (by exact_mod_cast pos) _
    have cap : ((m n).choose b:ℝ) ≤ (m n:ℝ)^b := by exact_mod_cast Nat.choose_le_pow (m n) b
    have card : (A n).card=(m n).choose b := Finset.card_powersetCard _ _
    have each (S) (hs : S∈A n) : |f n S-c/(m n:ℝ)^b| ≤ (ε/2)/(m n:ℝ)^b := by
      apply (le_div_iff₀ mp).mpr
      rw [←abs_of_pos mp,←abs_mul,abs_of_pos mp,sub_mul,div_mul_cancel₀ _ mp.ne',mul_comm]
      exact (good S hs).le
    have sm := (Finset.abs_sum_le_sum_abs (fun S => f n S-c/(m n:ℝ)^b) (A n)).trans (Finset.sum_le_sum each)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,card] at sm
    have bnd : ((m n).choose b:ℝ)*((ε/2)/(m n:ℝ)^b) ≤ ε/2 := by
      rw [←mul_div_assoc,div_le_iff₀ mp,mul_comm (ε/2)]
      exact mul_le_mul_of_nonneg_right cap (by positivity)
    have iden : ((m n).choose b:ℝ)*(c/(m n:ℝ)^b)=base n := by dsimp [base];ring
    rw [iden] at sm
    rw [Real.dist_eq,sub_zero]
    exact (sm.trans bnd).trans_lt (by linarith)
  simpa only [zero_add,sub_add_cancel] using diff.add bc

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.level_mass_limit
