import Erdos478AlternatingOrbitVariation

/-! Replacement of a new root count after an arbitrary earlier observation. -/

namespace Erdos478.JointPoisson
open Finset Equiv MulAction FrobeniusCounts

theorem integral_error {I : Type*} [Fintype I] (w a b : I → ℝ) (e : ℝ)
    (wn : ∀ i, 0≤w i) (he : ∀ i, |a i-b i|≤e) :
    |uniform I (fun i ↦ w i*a i)-uniform I (fun i ↦ w i*b i)| ≤ e*uniform I w := by
  let A (i : I) := w i*a i
  let B (i : I) := w i*b i
  have lo : uniform I (-(e • w)) ≤ uniform I (A-B) := by
    apply uniform_mono
    intro i
    change -(e*w i) ≤ w i*a i-w i*b i
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (he i)).1 (wn i)
    linarith only [h]
  have hi : uniform I (A-B) ≤ uniform I (e • w) := by
    apply uniform_mono
    intro i
    change w i*a i-w i*b i ≤ e*w i
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (he i)).2 (wn i)
    linarith only [h]
  rw [map_neg,map_smul,smul_eq_mul,map_sub] at lo
  rw [map_smul,smul_eq_mul,map_sub] at hi
  exact abs_le.mpr ⟨lo,hi⟩

/-- The statistic may depend on the whole preserved past and on the new count.
The bound scales with the mass of the observation, including zero-mass cells. -/
theorem replace_coset {G Y A : Type*} [Group G] [Fintype G] [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (N : Subgroup G) [Fintype N] (alt : alternatingGroup Y≤N.map (toPermHom G Y))
    (r : ℕ) (room : r+3≤Fintype.card Y) (w : G → ℝ) (wn : ∀ g,0≤w g)
    (wfix : ∀ (u:N) g, w (u.val*g)=w g) (past : G → A) (stable : ∀ (u:N) g, past (u.val*g)=past g)
    (F : A → ℕ → ℝ) (hf : ∀ a b,0≤F a b ∧ F a b≤1) :
    |uniform G (fun g ↦ w g*F (past g) (fixedCount Y g))-
      uniform G (fun g ↦ w g*step (F (past g)))| ≤ cost r*uniform G w := by
  let a (g : G) := uniform N (fun u ↦ F (past g) (fixedCount Y (u.val*g)))
  have rearrange : uniform G (fun g ↦ w g*F (past g) (fixedCount Y g)) =
      uniform G (fun g ↦ w g*a g) := by
    rw [← coset_average N (fun g ↦ w g*F (past g) (fixedCount Y g))]
    congr 1
    funext g
    simp_rw [wfix,stable]
    change uniform N (w g • (fun u : N ↦ F (past g) (fixedCount Y (u.val*g)))) = _
    rw [map_smul,smul_eq_mul]
  rw [rearrange]
  exact integral_error w a (fun g ↦ step (F (past g))) _ wn
    (fun g ↦ alternating_test N alt g r room (F (past g)) (hf _))

#print axioms integral_error
#print axioms replace_coset
end Erdos478.JointPoisson
