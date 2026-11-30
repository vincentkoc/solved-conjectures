import Green51RobustTilingThreshold
import Green51HistogramPressure
import Green51ExtremalTranslatePartitions
import Green51CriticalTilingBudgets

/-! # A sharp exponential menu threshold for near tilings -/

open scoped Pointwise

open Finset Real Filter Topology Green51ExactTilingMenus
namespace Green51NearTilingMenus
open scoped Classical Pointwise

theorem explicit_share {ε : ℝ} (ep : 0<ε) (eu : ε≤1) :
    uncovered_share ε=ε/(8*(1+2*log (16/ε))) := by
  have t : activity ε=ε/16 := min_eq_right (by linarith)
  have p : 0<ε/16 := by positivity
  have n : log (ε/16)≤0 := log_nonpos p.le (by linarith)
  have inv : 16/ε=(ε/16)⁻¹ := by rw [inv_div]
  rw [uncovered_share,hole_penalty,t,log_pow,abs_of_nonpos (by push_cast;linarith),
    inv,log_inv]
  push_cast
  ring

theorem literal_holes {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G] {b a : ℕ} (D : Finset (Finset G))
    {B : Finset G} (sz : B.card=b) (shape : ∀ A∈D,A.card=a) (order : Fintype.card G=b*a) (δ : ℝ) :
    B∉near_menu D b δ ↔ ∀ A∈D,((B+A).card:ℝ)+δ*Fintype.card G<Fintype.card G := by
  have gap (A : Finset G) : (holes B A:ℝ)=(Fintype.card G:ℝ)-(B+A).card := by
    rw [holes,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  simp only [near_menu,mem_biUnion,not_exists,not_and,mem_near_sample,sz,true_and,not_le]
  constructor <;> intro h A ha <;> specialize h A ha <;> rw [order,Nat.cast_mul] at * <;>
    first | rw [shape A ha,gap] at h;linarith only [h] | rw [shape A ha,gap];linarith only [h]

theorem original {G : ℕ → Type*} [∀ r,AddGroup (G r)] [∀ r,DecidableEq (G r)] [∀ r,Fintype (G r)]
    (a b : ℕ → ℕ) (D : (r : ℕ) → Finset (Finset (G r))) {ε : ℝ} (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ r in atTop,Fintype.card (G r)=b r*a r)
    (shape : ∀ᶠ r in atTop,∀ A∈D r,A.card=a r)
    (budget : ∀ᶠ r in atTop,log ((D r).card+1:ℝ)≤(1-ε)*b r) :
    (0<uncovered_share ε ∧ ∀ᶠ r in atTop,near_fraction (D r) (b r) (uncovered_share ε)≤exp (-(ε/2)*(b r:ℝ))) ∧
    (Tendsto (fun n : ℕ => success_fraction (coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))) (n+2)) atTop (𝓝 1) ∧
     Tendsto (fun n : ℕ => log (((coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))).card:ℝ)+1)/(n+2)) atTop (𝓝 1)) :=
    ⟨⟨share_positive ep,eventual_holes a b D ep ga gb order shape budget⟩,realized_threshold⟩

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.explicit_share
#print axioms Green51NearTilingMenus.literal_holes
#print axioms Green51NearTilingMenus.original
