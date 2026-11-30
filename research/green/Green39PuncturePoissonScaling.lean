import Green39ScaledGapMoments
import Green51OmissionMomentScales
import Green39OccupiedCuts

/-! # Poisson scaling of puncture counts in uniform cyclic compositions -/

open Filter Real Finset Green39TrimmedTupleBounds Green39LocalObstructionMoments
open Green39ScaledGapMoments Green39UniformSpacingApproximation
open scoped Topology

namespace Green39PuncturePoissonScaling

theorem key_limit (k n m t : ℕ → ℕ) {lam β : ℝ}
    (positive : ∀ᶠ u in atTop, 0 < m u)
    (base : Tendsto (fun u => decay (k u) (n u)) atTop (𝓝 1))
    (full : Tendsto (fun u => (k u:ℝ)*decay (k u) (n u)^(m u)) atTop (𝓝 lam))
    (depth : Tendsto (fun u => decay (k u) (n u)^(t u)) atTop (𝓝 β)) :
    Tendsto (fun u => (k u:ℝ)*decay (k u) (n u)^(m u-1)) atTop (𝓝 lam) ∧
      Tendsto (fun u => (k u:ℝ)*intensity (k u) (n u) (m u) (t u)) atTop (𝓝 (lam*(2-β))) := by
  have one := full.div base (by norm_num : (1:ℝ)≠0)
  rw [div_one] at one
  have less : Tendsto (fun u => (k u:ℝ)*decay (k u) (n u)^(m u-1)) atTop (𝓝 lam) := by
    apply one.congr'
    filter_upwards [positive] with u hu
    let r := decay (k u) (n u)
    have rp : 0<r := exp_pos _
    change (k u:ℝ)*r^(m u)/r=(k u:ℝ)*r^(m u-1)
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    rw [hs,pow_succ,Nat.succ_sub_one]
    field_simp
  refine ⟨less,?_⟩
  have h := (full.add less).sub (full.mul depth)
  rw [show lam+lam-lam*β=lam*(2-β) by ring] at h
  apply h.congr
  intro u
  dsimp [intensity]
  rw [pow_add]
  ring

theorem rotations {k : ℕ} (large : 3 ≤ k) :
    (∀ i : Fin k, i ≠ finRotate k i) ∧ (∀ i : Fin k, i ≠ finRotate k (finRotate k i)) := by
  constructor <;> intro i eqn <;> have hv := congrArg Fin.val eqn <;>
    simp only [Green39OccupiedCuts.successor] at hv <;> have hi := i.isLt <;>
    split_ifs at hv <;> omega

theorem coefficient (k : ℕ → ℕ) (x : ℕ → ℝ) (j : ℕ) {θ : ℝ}
    (grow : Tendsto k atTop atTop) (scale : Tendsto (fun u => (k u:ℝ)*x u) atTop (𝓝 θ)) :
    Tendsto (fun u => ((k u).choose j:ℝ)*(x u)^j) atTop (𝓝 (θ^j/j.factorial)) := by
  have h := ((Green51BalancedOmissions.choose_normalized j).comp grow).mul (scale.pow j)
  rw [one_div,inv_mul_eq_div] at h
  apply h.congr'
  filter_upwards [grow.eventually_ge_atTop 1] with u hu
  have kp : (k u:ℝ)≠0 := by exact_mod_cast (show k u≠0 by omega)
  dsimp
  rw [mul_pow]
  field_simp

#print axioms key_limit
#print axioms rotations
#print axioms coefficient

end Green39PuncturePoissonScaling
