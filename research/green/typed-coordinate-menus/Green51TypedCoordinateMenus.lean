import Green51OccupancyMenuUpper
import Green51CoordinateTypeWindow
import Green51ProfileMenuBudgets

/-! # Sharp menu entropy and critical windows for prescribed sumset histograms -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise Topology
variable {d : ℕ} (w : Fin (d+1) → ℕ)

theorem cyclic_order (wp : 0<total_mass w) :
    ∀ᶠ n : ℕ in atTop,Fintype.card (ZMod ((n*total_mass w-1)+1))=n*total_mass w := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [ZMod.card,Nat.sub_add_cancel (Nat.mul_pos np wp)]

/-- The same Poisson entropy excludes every smaller prescribed menu and is attained
by coordinate subgroups on powers of explicit cyclic groups. -/
theorem original (wp : 0<total_mass w) (mean : (∑ j,w j*j.val)=total_mass w) {ε : ℝ} (ep : 0<ε) :
    (∃ N : ℕ,∀ {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G] (menu : Finset (Finset G)) (a b : ℕ),
      N≤a → N≤b → Fintype.card G=b*a → (∀ A∈menu,A.card=a) →
      (menu.card:ℝ)≤exp (b*(shape_cost w-2*ε)) →
        fraction menu b (proportions w (total_mass w))≤exp (-ε*b)) ∧
    Tendsto (fun n : ℕ => log (1+(budget w n n:ℝ))/((n*total_mass w:ℕ):ℝ)) atTop (𝓝 (shape_cost w)) ∧
    Tendsto (physical w (fun n => ZMod ((n*total_mass w-1)+1)) (fun n => budget w n n)) atTop (𝓝 1) := by
  obtain ⟨nn,off,total⟩ := finite_law w wp
  exact ⟨subcritical _ _ nn off total ep,budget_entropy w wp,
    abundant w _ wp mean _ (cyclic_order w wp) (Eventually.of_forall (fun n => by unfold budget;omega)) (growing_budget w wp)⟩

theorem critical_probability (wp : 0<total_mass w) (mean : (∑ j,w j*j.val)=total_mass w) {c : ℝ} (cc : 0≤c) :
    Tendsto (physical w (fun n => ZMod ((n*total_mass w-1)+1)) (fun n => budget w c n)) atTop (𝓝 (1-exp (-c))) :=
  critical w _ wp mean _ (cyclic_order w wp) (Eventually.of_forall (fun n => by unfold budget;omega)) (fixed_budget w wp cc)

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.cyclic_order
#print axioms Green51TypedCoordinateMenus.original
#print axioms Green51TypedCoordinateMenus.critical_probability
