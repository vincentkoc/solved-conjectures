import Green51EmptyBinFrontier

/-! # One sequence of coordinate menus with vanishing rate slack -/

open scoped Pointwise

open Finset Real Filter Green51EmptyBinFrontier Green51NearTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Topology

noncomputable def precision (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem precision_limit : Tendsto precision atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0)
  simpa only [Function.comp_def,one_div] using
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))))

theorem near_menu_at_index {t : ℝ} (tp : 0<t) (n : ℕ) :
    ∃ (b L : ℕ),n<b ∧ 3≤L ∧ log (1+(L:ℝ))/(b:ℝ)≤cost t+precision n ∧
      1-precision n≤near_fraction (cyclic_menu b L) b (share t) := by
  have ep : 0<precision n := by unfold precision;positivity
  obtain ⟨W,L,wp,large,low,high⟩ := attainment tp ep (le_refl (share t))
  have g : Tendsto (fun i : ℕ => i*W) atTop atTop := by
    apply tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i wp) tendsto_id
  obtain ⟨i,⟨cap,hit⟩,grow⟩ := ((low.and (high.eventually_const_lt (show 1-precision n<1 by linarith))).and (g.eventually_gt_atTop n)).exists
  have pos : (0:ℝ)<(i*W:ℕ) := by exact_mod_cast (show 0 < i*W by omega)
  exact ⟨i*W,L i,grow,large i,(div_le_iff₀ pos).mpr cap,hit.le⟩

theorem diagonal_choice {t : ℝ} (tp : 0<t) :
    ∃ (b L : ℕ → ℕ),Tendsto b atTop atTop ∧ (∀ n,3≤L n) ∧
      (∀ n,log (1+(L n:ℝ))/(b n:ℝ)≤cost t+precision n) ∧
      Tendsto (fun n => near_fraction (cyclic_menu (b n) (L n)) (b n) (share t)) atTop (𝓝 1) := by
  choose b L grow large rate prob using near_menu_at_index tp
  refine ⟨b,L,tendsto_atTop_mono (fun n => (grow n).le) tendsto_id,large,rate,?_⟩
  have low := (tendsto_const_nhds (x:=(1:ℝ))).sub precision_limit
  rw [sub_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (Eventually.of_forall prob) (Eventually.of_forall (fun n => near_at_most_one _ _ _))

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.precision
#print axioms Green51NearCoverRigidity.precision_limit
#print axioms Green51NearCoverRigidity.near_menu_at_index
#print axioms Green51NearCoverRigidity.diagonal_choice
