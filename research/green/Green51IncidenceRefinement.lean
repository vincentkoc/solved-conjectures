import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Perm

namespace Green51IncidenceRefinement
open Finset
variable {P W : Type*} [Fintype P] [Fintype W]

/-- A sum over incident vertices records a signature preserved by the action. -/
def weight (inc : P → W → Bool) (color : W → ℕ) (p : P) : ℕ :=
  ∑ w : W, if inc p w then 2 ^ (8 * color w) else 0

omit [Fintype P] in
theorem weight_fixed (inc : P → W → Bool) (color : W → ℕ)
    (σ : Equiv.Perm P) (τ : Equiv.Perm W)
    (edge : ∀ p w, inc (σ p) (τ w) = inc p w)
    (word : ∀ w, color (τ w) = color w) (i : P) :
    weight inc color (σ i) = weight inc color i := by
  classical
  unfold weight
  calc
    _ = ∑ w : W, if inc (σ i) (τ w) then 2 ^ (8 * color (τ w)) else 0 :=
      (Equiv.sum_comp τ _).symm
    _ = _ := by simp_rw [edge,word]

/-- Compress the two degrees of refinement by arbitrary tables of natural labels. -/
def refine (inc : P → W → Bool) (wordID : ℕ → ℕ) (pointID : ℕ → ℕ → ℕ)
    (color : P → ℕ) (i : P) : ℕ :=
  pointID (color i) (weight inc (fun w => wordID (weight (fun j a => inc a j) color w)) i)

theorem refine_fixed (inc : P → W → Bool) (wordID : ℕ → ℕ)
    (pointID : ℕ → ℕ → ℕ) (color : P → ℕ) (σ : Equiv.Perm P)
    (τ : Equiv.Perm W) (edge : ∀ p w, inc (σ p) (τ w) = inc p w)
    (fixed : ∀ i, color (σ i) = color i) (i : P) :
    refine inc wordID pointID color (σ i) = refine inc wordID pointID color i := by
  unfold refine
  rw [fixed]
  apply congrArg
  apply weight_fixed inc _ σ τ edge
  intro w
  exact congrArg wordID (weight_fixed (fun j a => inc a j) color τ σ (fun j a => edge a j) fixed w)
end Green51IncidenceRefinement
#print axioms Green51IncidenceRefinement.refine_fixed
