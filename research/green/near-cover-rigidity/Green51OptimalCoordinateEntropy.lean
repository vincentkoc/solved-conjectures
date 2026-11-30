import Green51DiagonalNearCovers
import Green51CoverRateConverse

/-! # Coordinate subgroups attaining the exact near-cover entropy -/

open scoped Pointwise

open Finset Real Filter Green51EmptyBinFrontier Green51NearTilingMenus Green51ExactTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Topology

theorem kernel_orders {b L : ℕ} (bp : 0<b) (lp : 0<L) :
    Fintype.card (Fin L → ZMod ((b-1)+1))=b*b^(L-1) ∧
    ∀ A∈cyclic_menu b L,A.card=b^(L-1) := by
  have base : Fintype.card (ZMod ((b-1)+1))=b := by rw [ZMod.card,Nat.sub_add_cancel bp]
  constructor
  · rw [Fintype.card_fun,Fintype.card_fin,base]
    conv_lhs => rw [show L=L-1+1 from (Nat.sub_add_cancel lp).symm,pow_succ]
    exact Nat.mul_comm _ _
  · intro A am
    obtain ⟨i,_,rfl⟩ := mem_image.mp am
    rw [kernel_size,base]

theorem kernel_growth (b L : ℕ → ℕ) (gb : Tendsto b atTop atTop) (large : ∀ n,3≤L n) :
    Tendsto (fun n => b n^(L n-1)) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by have := large n;omega : L n-1≠0) _) gb

theorem coordinate_entropy {t : ℝ} (tp : 0<t) (tu : t≤1) :
    ∃ (b L : ℕ → ℕ),Tendsto b atTop atTop ∧ (∀ n,3≤L n) ∧
      Tendsto (fun n => log (1+(L n:ℝ))/(b n:ℝ)) atTop (𝓝 (cost t)) ∧
      Tendsto (fun n => near_fraction (cyclic_menu (b n) (L n)) (b n) (share t)) atTop (𝓝 1) := by
  obtain ⟨b,L,gb,large,rate,prob⟩ := diagonal_choice tp
  refine ⟨b,L,gb,large,?_,prob⟩
  have gs := (gb.eventually_gt_atTop 0).mono (fun n hn => kernel_orders hn (show 0<L n by have := large n;omega))
  apply tendsto_order.mpr
  constructor
  · intro u hu
    apply converse_lower (fun n => b n^(L n-1)) b L (fun n => cyclic_menu (b n) (L n)) tp tu
      (by norm_num : (0:ℝ)<1/2) (kernel_growth b L gb large) gb (gs.mono (fun n h => h.1)) (gs.mono (fun n h => h.2))
      (Eventually.of_forall (fun n => menu_size _ _)) _ hu
    exact (prob.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).mono (fun _ h => h.le)
  · intro u hu
    have lim := (tendsto_const_nhds (x:=cost t)).add precision_limit
    rw [add_zero] at lim
    exact (lim.eventually_lt_const hu).mono (fun n h => (rate n).trans_lt h)

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.kernel_orders
#print axioms Green51NearCoverRigidity.kernel_growth
#print axioms Green51NearCoverRigidity.coordinate_entropy
