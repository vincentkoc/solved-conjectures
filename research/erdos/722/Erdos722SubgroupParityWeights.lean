import Erdos722SubgroupMassEnvelope

/-! # Pointwise subgroup profile limits in each parity of dimension -/

namespace Erdos722.SlopeLimit
open Filter Topology Real
noncomputable section

/-- In fixed parity only the zero-intersection, full-span strata survive. -/
def limitWeight (e : ℕ) (z : Parts) : ℝ :=
  let (k,t,u,v,w) := z
  if k=0 ∧ t=0 ∧ (u+v+w)%2=e%2 then
    powTwo (-(axisLoss u v w/4))/(phi u*phi v*phi w) else 0

theorem positive_defect_limit (e k t u v w : ℕ) (hk : 0<k+t) :
    Tendsto (fun n : ℕ => weight (2*n+e) (k,t,u,v,w)) atTop (𝓝 0) := by
  have rate : Tendsto (fun n : ℕ => (4096:ℝ)*(powTwo (-1))^n) atTop (𝓝 0) := by
    have h : powTwo (-1)<1 := exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by norm_num) (log_pos (by norm_num)))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (powTwo_pos _).le h).const_mul 4096
  apply squeeze_zero (fun n => weight_nonneg _ _) _ rate
  intro n
  apply (weight_upper _ k t u v w).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have dim : (1:ℝ)≤(k:ℝ)+t := by exact_mod_cast (show 1≤k+t by omega)
  have ax := axisLoss_ge (u:ℝ) v w
  have le : (n:ℝ)≤loss (2*n+e:ℕ) k t u v w := by
    unfold loss
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr dim) (show 0≤(2:ℝ)*n+e by positivity),
      sq_nonneg ((k:ℝ)-t),sq_nonneg (u:ℝ),sq_nonneg (v:ℝ),sq_nonneg (w:ℝ)]
  simpa only [one_mul] using (powTwo_mono (neg_le_neg le)).trans_eq
    (by simpa only [one_mul] using powTwo_neg_mul_nat 1 n)

theorem parity_fits (e u v w : ℕ) : ∀ᶠ n : ℕ in atTop,
    fits (2*n+e) (0,0,u,v,w) ↔ (u+v+w)%2=e%2 := by
  filter_upwards [eventually_ge_atTop (u+v+w)] with n hn
  dsimp [fits,used]
  omega

theorem relations_escape (e u v w : ℕ) :
    Tendsto (fun n : ℕ => relationDim (2*n+e) (0,0,u,v,w)) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m+u+v+w)] with n hn
  dsimp [relationDim,used]
  omega

theorem weight_pointwise (e : ℕ) (z : Parts) :
    Tendsto (fun n : ℕ => weight (2*n+e) z) atTop (𝓝 (limitWeight e z)) := by
  obtain ⟨k,t,u,v,w⟩ := z
  by_cases positive : 0<k+t
  · have bad : ¬(k=0 ∧ t=0 ∧ (u+v+w)%2=e%2) := by omega
    simpa [limitWeight,bad] using positive_defect_limit e k t u v w positive
  have hk : k=0 := by omega
  have ht : t=0 := by omega
  subst k t
  by_cases par : (u+v+w)%2=e%2
  · have growth : Tendsto (fun n : ℕ => 2*n+e) atTop atTop := by
      apply tendsto_atTop.2
      intro m
      filter_upwards [eventually_ge_atTop m] with n hn
      omega
    have ratio := (phi_tendsto.comp growth).div (phi_tendsto.comp (relations_escape e u v w)) phiLimit_pos.ne'
    let C := powTwo (-(axisLoss u v w/4))/(phi u*phi v*phi w)
    have law : Tendsto (fun n : ℕ => C*(phi (2*n+e)/phi (relationDim (2*n+e) (0,0,u,v,w))))
        atTop (𝓝 C) := by simpa [Function.comp_def,div_self phiLimit_pos.ne'] using ratio.const_mul C
    simpa only [limitWeight,par,and_self,if_true] using law.congr' (by
      filter_upwards [parity_fits e u v w] with n ok
      rw [weight_formula _ 0 0 u v w (ok.mpr par)]
      simp only [loss,Nat.cast_zero,add_zero,mul_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_add,phi,one_mul,C]
      ring)
  · have zero : (fun n : ℕ => weight (2*n+e) (0,0,u,v,w)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [parity_fits e u v w] with n ok
      rw [weight,if_neg (fun h => par (ok.mp h))]
    simpa [limitWeight,par] using (tendsto_const_nhds (x:=(0:ℝ))).congr' zero.symm

#print axioms weight_pointwise

#print axioms positive_defect_limit
end
end Erdos722.SlopeLimit