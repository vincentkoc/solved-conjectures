import Green51TilingMenuRates
import Green51CriticalTilingBudgets
import Green51TilingTransversals

/-! # Sharp menu growth for exact translate tilings -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical Pointwise

theorem literal_samples {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]
    (D : Finset (Finset G)) (B : Finset G) (b : ℕ) :
    B∈covers D b ↔ B.card=b ∧ ∃ A∈D,∀ x:G,∃ v∈B,∃ y∈A,v+y=x := by
  simp only [covers,mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨sz,A,ha,full⟩
    exact ⟨sz,A,ha,fun x => Finset.mem_add.mp (show x∈B+A by rw [full];exact mem_univ _)⟩
  · rintro ⟨sz,A,ha,hit⟩
    exact ⟨sz,A,ha,eq_univ_of_forall (fun x => Finset.mem_add.mpr (hit x))⟩

theorem abundant_group_shape (n : ℕ) :
    ∀ A∈coordinate_menu (ZMod (n+2)) (abundant_budget (n+2)),
      A.card*(n+2)=Fintype.card (Fin (abundant_budget (n+2)) → ZMod (n+2)) := by
  intro A h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  have lp : 0<abundant_budget (n+2) := by unfold abundant_budget calibrated_menu; omega
  rw [kernel_size,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_succ]
  congr 1 <;> omega

theorem original {G : ℕ → Type*} [∀ r,AddGroup (G r)] [∀ r,DecidableEq (G r)] [∀ r,Fintype (G r)]
    (a b : ℕ → ℕ) (D : (r : ℕ) → Finset (Finset (G r))) {ε : ℝ} (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈D r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((D r).card+1:ℝ)≤(1-ε)*b r) :
    (∀ᶠ r in atTop,success_fraction (D r) (b r)≤exp (-(ε/2)*(b r:ℝ))) ∧
    (∀ c : ℝ,0≤c → Tendsto (fun n : ℕ => success_fraction
      (coordinate_menu (ZMod (n+1)) (calibrated_menu c (n+1))) (n+1)) atTop (𝓝 (1-exp (-c)))) ∧
    (Tendsto (fun n : ℕ => success_fraction (coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))) (n+2)) atTop (𝓝 1) ∧
     Tendsto (fun n : ℕ => log (((coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))).card:ℝ)+1)/(n+2)) atTop (𝓝 1)) :=
  ⟨subcritical_bound a b D ep ga gb order shape budget,fun _ h => calibrated_success h,realized_threshold⟩

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.literal_samples
#print axioms Green51ExactTilingMenus.abundant_group_shape
#print axioms Green51ExactTilingMenus.original
