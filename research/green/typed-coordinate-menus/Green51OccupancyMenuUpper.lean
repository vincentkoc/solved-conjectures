import Green51OccupancyMenuCounts

/-! # Subcritical menus for a prescribed representation profile -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise

theorem subcritical (S : Finset ℕ) (μ : ℕ → ℝ) (nn : ∀ j,0≤μ j) (off : ∀ j∉S,μ j=0)
    (total : ∑ j∈S,μ j=1) {ε : ℝ} (ep : 0<ε) :
    ∃ N : ℕ,∀ {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G] (menu : Finset (Finset G)) (a b : ℕ),
      N≤a → N≤b → Fintype.card G=b*a → (∀ A∈menu,A.card=a) →
      (menu.card:ℝ)≤exp (b*(poisson_cost S μ-2*ε)) → fraction menu b μ≤exp (-ε*b) := by
  obtain ⟨N,bound⟩ := universal_poisson_upper S μ nn off total ep
  refine ⟨N,?_⟩
  intro G _ _ _ menu a b aN bN order shape size
  have single (A) (mem : A∈menu) := bound A b (by rwa [shape A mem]) bN (by rwa [shape A mem])
  apply (fraction_bound menu b μ single).trans
  apply (mul_le_mul_of_nonneg_right size (exp_pos _).le).trans
  rw [←exp_add]
  apply exp_le_exp.mpr
  linarith only [show b*(poisson_cost S μ-2*ε)+b*(-poisson_cost S μ+ε)= -ε*b by ring]

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.subcritical
