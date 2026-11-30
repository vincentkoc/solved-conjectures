import Green51OptimalCoordinateEntropy
import Green51HistogramExcessRates
import Green51CriticalTilingBudgets

/-! # Stability of the full histogram for every near-optimal covering witness -/

open scoped Pointwise

open Finset Real Filter Green51EmptyBinFrontier Green51NearTilingMenus Green51ExactTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Pointwise Topology

/-- At rate I plus γ, every near-cover witness has the tilted histogram up to
total variation η, apart from an exponentially small fraction of samples when γ < 2η². -/
theorem original {G : ℕ → Type*} [∀ n,AddGroup (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (a b : ℕ → ℕ) (menu : (n : ℕ) → Finset (Finset (G n))) {t η γ ρ : ℝ}
    (tp : 0<t) (tu : t≤1) (ep : 0<η) (rp : 0<ρ) (gap : ρ<2*η^2-γ)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop,Fintype.card (G n)=b n*a n) (shape : ∀ᶠ n in atTop,∀ A∈menu n,A.card=a n)
    (budget : ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,log ((menu n).card+1:ℝ)≤(cost t+γ+ε)*b n) :
    ∀ᶠ n in atTop,fraction (menu n) (b n) t η≤exp (-ρ*b n) := by
  let ε := (2*η^2-γ-ρ)/3
  have pos : 0<ε := by dsimp [ε];linarith
  apply interior_rate a b menu tp tu ep pos ga gb order shape
  apply (budget ε pos).mono
  intro n h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  dsimp [ε]
  linarith

theorem actual_menu_size {b : ℕ} (wide : 1<b) (L : ℕ) : (cyclic_menu b L).card=L := by
  have ord : Fintype.card (ZMod ((b-1)+1))=b := by rw [ZMod.card,Nat.sub_add_cancel (by omega)]
  letI : Nontrivial (ZMod ((b-1)+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [ord];exact wide)
  exact distinct_coordinates _ L

/-- A single family has the exact optimal rate, succeeds with probability tending to one,
and for every fixed positive tolerance suppresses all atypical witnesses exponentially. -/
theorem attained {t : ℝ} (tp : 0<t) (tu : t≤1) :
    ∃ (b L : ℕ → ℕ),Tendsto b atTop atTop ∧ (∀ n,3≤L n) ∧
      (∀ᶠ n in atTop,(cyclic_menu (b n) (L n)).card=L n) ∧
      Tendsto (fun n => log (1+(L n:ℝ))/(b n:ℝ)) atTop (𝓝 (cost t)) ∧
      Tendsto (fun n => near_fraction (cyclic_menu (b n) (L n)) (b n) (share t)) atTop (𝓝 1) ∧
      ∀ η ρ : ℝ,0<η → 0<ρ → ρ<2*η^2 → ∀ᶠ n in atTop,
        fraction (cyclic_menu (b n) (L n)) (b n) t η≤exp (-ρ*b n) := by
  obtain ⟨b,L,gb,large,rate,success⟩ := coordinate_entropy tp tu
  have size := (gb.eventually_gt_atTop 1).mono (fun n hn => actual_menu_size hn (L n))
  refine ⟨b,L,gb,large,size,rate,success,?_⟩
  intro η ρ ep rp gap
  have gs := (gb.eventually_gt_atTop 0).mono (fun n hn => kernel_orders hn (show 0<L n by have := large n;omega))
  apply original (fun n => b n^(L n-1)) b _ tp tu ep rp (by simpa only [sub_zero] using gap : ρ<2*η^2-0)
    (kernel_growth b L gb large) gb (gs.mono (fun n h => h.1)) (gs.mono (fun n h => h.2))
  intro ε pos
  filter_upwards [size,rate.eventually_lt_const (lt_add_of_pos_right _ pos),gb.eventually_gt_atTop 0] with n card h bn
  rw [card,add_comm ((L n):ℝ) 1,add_zero]
  exact ((div_lt_iff₀ (show (0:ℝ)<b n by exact_mod_cast bn)).mp h).le

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.original
#print axioms Green51NearCoverRigidity.actual_menu_size
#print axioms Green51NearCoverRigidity.attained
