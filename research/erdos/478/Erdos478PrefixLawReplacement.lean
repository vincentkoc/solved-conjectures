import Erdos478IndependentCountHistory
import Erdos478GapKernelVariation

/-! Iterating conditional replacement for arbitrary bounded functions of an entire history. -/

namespace Erdos478.JointPoisson
open Finset FrobeniusCounts

def countVector {G : Type*} (Z : ℕ → G → ℕ) (n : ℕ) (g : G) : Counts n := fun i ↦ Z i.val g

theorem countVector_snoc {G : Type*} (Z : ℕ → G → ℕ) (n : ℕ) (g : G) :
    Fin.snoc (countVector Z n g) (Z n g) = countVector Z (n+1) g := Fin.snoc_init_self (α:=fun _ ↦ ℕ) (countVector Z (n+1) g)

noncomputable def observed {G : Type*} [Fintype G] (w : G → ℝ) (Z : ℕ → G → ℕ) {n : ℕ}
    (F : Counts n → ℝ) := uniform G (fun g ↦ w g*F (countVector Z n g))

theorem telescope {G : Type*} [Fintype G] (w : G → ℝ) (Z : ℕ → G → ℕ) (T : ℕ) (err : ℕ → ℝ)
    (one : ∀ i<T, ∀ F : Counts (i+1) → ℝ, (∀ x,0≤F x ∧ F x≤1) →
      |observed w Z F-observed w Z (fun a : Counts i ↦ step (fun b ↦ F (Fin.snoc a b)))| ≤ err i*uniform G w)
    (n : ℕ) (ht : n≤T) (F : Counts n → ℝ) (hf : ∀ x,0≤F x ∧ F x≤1) :
    |observed w Z F-productMean F*uniform G w| ≤ (∑ i∈range n,err i)*uniform G w := by
  induction n with
  | zero =>
    rw [product_zero]
    have h : (fun g ↦ w g*F (countVector Z 0 g)) = F Fin.elim0 • w := by
      funext g
      change w g*F (countVector Z 0 g) = F Fin.elim0*w g
      rw [Subsingleton.elim (countVector Z 0 g) Fin.elim0,mul_comm]
    simp [observed,h]
  | succ n ih =>
    let f (a : Counts n) := step (fun b ↦ F (Fin.snoc a b))
    have h1 := one n (by omega) F hf
    have h2 := ih (by omega) f (fun a ↦ step_bounds (fun b ↦ hf _))
    have eq : productMean F=productMean f := product_succ F hf
    rw [eq]
    calc
      _ ≤ |observed w Z F-observed w Z f| + |observed w Z f-productMean f*uniform G w| := abs_sub_le _ _ _
      _ ≤ err n*uniform G w+(∑ i∈range n,err i)*uniform G w := add_le_add h1 h2
      _ = _ := by rw [sum_range_succ]; ring

#print axioms countVector_snoc
#print axioms telescope
end Erdos478.JointPoisson
