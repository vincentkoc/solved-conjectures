import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A finite upper tail for common blocks under independent local choices -/
namespace Erdos722.RefinementPacking
open Finset Real
noncomputable section
variable {J G : Type*} [Fintype J] [Fintype G]

theorem exp_chord {s x : ℝ} (hx : 0≤x) (one : x≤1) :
    exp (s*x)≤1+(exp s-1)*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr one) hx (show 1-x+x=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  rw [mul_comm s x]
  linarith only [h]

theorem row_moment (z : G → ℝ) {s ρ : ℝ} (hs : 0≤s) (lo : ∀ g,0≤z g)
    (hi : ∀ g,z g≤1) (mean : ∑ g,z g≤Fintype.card G * ρ) :
    (∑ g,exp (s*z g))≤Fintype.card G*(1+(exp s-1)*ρ) := by
  have pos : 0≤exp s-1 := by linarith only [one_le_exp hs]
  calc _ ≤ ∑ g : G,(1+(exp s-1)*z g) := sum_le_sum fun g _ => exp_chord (lo g) (hi g)
       _ = Fintype.card G+(exp s-1)*∑ g,z g := by simp [sum_add_distrib,mul_sum]
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left mean pos]

variable [DecidableEq J]

/-- The sum is over all labelled words, retaining their exact multiplicities. -/
theorem independent_moment (z : J → G → ℝ) {s ρ : ℝ} (hs : 0≤s)
    (lo : ∀ j g,0≤z j g) (hi : ∀ j g,z j g≤1)
    (mean : ∀ j,∑ g,z j g≤Fintype.card G * ρ) :
    (∑ w : J → G,exp (s*∑ j,z j (w j))) ≤
      (Fintype.card G*(1+(exp s-1)*ρ))^Fintype.card J := by
  classical
  calc _ = ∑ w : J → G,∏ j,exp (s*z j (w j)) := by simp_rw [mul_sum,exp_sum]
       _ = ∏ j,∑ g,exp (s*z j g) := (Fintype.prod_sum (fun j (g : G) => exp (s*z j g))).symm
       _ ≤ ∏ _ : J,(Fintype.card G*(1+(exp s-1)*ρ)) :=
         prod_le_prod (fun j _ => sum_nonneg fun _ _ => (exp_pos _).le)
           (fun j _ => row_moment (z j) hs (lo j) (hi j) (mean j))
       _ = _ := by simp

theorem upper_tail (z : J → G → ℝ) {s ρ θ : ℝ} (hs : 0≤s)
    (lo : ∀ j g,0≤z j g) (hi : ∀ j g,z j g≤1)
    (mean : ∀ j,∑ g,z j g≤Fintype.card G * ρ)
    (W : Finset (J → G)) (large : ∀ w∈W,θ*Fintype.card J ≤ ∑ j,z j (w j)) :
    (W.card:ℝ)*exp (s*(θ*Fintype.card J))≤(Fintype.card G*(1+(exp s-1)*ρ))^Fintype.card J := by
  classical
  calc _ = ∑ _w∈W,exp (s*(θ*Fintype.card J)) := by simp
       _ ≤ ∑ w∈W,exp (s*∑ j,z j (w j)) :=
         sum_le_sum fun w hw => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (large w hw) hs)
       _ ≤ ∑ w : J → G,exp (s*∑ j,z j (w j)) :=
         sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
       _ ≤ _ := independent_moment z hs lo hi mean

#print axioms upper_tail
end
end Erdos722.RefinementPacking
