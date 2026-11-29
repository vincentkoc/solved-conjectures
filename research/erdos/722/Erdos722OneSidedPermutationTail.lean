import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-! A lower tail for sums of independent nonnegative finite observations. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

private theorem negative_quadratic {x : ℝ} (hx : 0≤x) : exp (-x)≤1-x+x^2 := by
  rw [exp_neg,←one_div]
  have den : 0<1+x := by linarith
  have e := (one_div_le_one_div_of_le den (by linarith only [add_one_le_exp x] : 1+x≤exp x))
  apply e.trans
  apply (div_le_iff₀ den).mpr
  nlinarith only [pow_nonneg hx 3]

theorem row_negative_moment {G : Type*} [Fintype G] (f : G → ℝ) (nz : ∀ g,0≤f g)
    {s μ K : ℝ} (ss : 0≤s) (mean : (∑ g,f g)=Fintype.card G*μ)
    (second : (∑ g,(f g)^2)≤K*(Fintype.card G*μ)) :
    ∑ g,exp (-s*f g)≤Fintype.card G*exp ((-s+s^2*K)*μ) := by
  have term (g : G) : exp (-s*f g)≤1-s*f g+s^2*(f g)^2 := by
    simpa only [neg_mul,mul_pow] using negative_quadratic (mul_nonneg ss (nz g))
  have b := sum_le_sum (s:=(univ:Finset G)) (fun g _ => term g)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,mean] at b
  have q := mul_le_mul_of_nonneg_left second (sq_nonneg s)
  apply b.trans
  calc
    _ ≤ (Fintype.card G:ℝ)*(1+(-s+s^2*K)*μ) := by linarith only [q]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp ((-s+s^2*K)*μ)])
      (Nat.cast_nonneg _)

theorem summed_lower_tail {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G]
    (f : J → G → ℝ) (μ : J → ℝ) {s K δ : ℝ} (ss : 0≤s) (pos : ∀ j g,0≤f j g)
    (mean : ∀ j,∑ g,f j g=Fintype.card G*μ j)
    (second : ∀ j,(∑ g,(f j g)^2)≤K*(Fintype.card G*μ j))
    (W : Finset (J→G)) (small : ∀ w∈W, (∑ j,f j (w j))≤(∑ j,μ j)-δ) :
    (W.card:ℝ) ≤ Fintype.card (J→G)*exp (-s*δ+s^2*K*(∑ j,μ j)) := by
  classical
  let b := (-s+s^2*K)
  let M := ∑ j,μ j
  have each (w : J→G) (hw : w∈W) : exp (-s*(M-δ))≤exp (-s*∑ j,f j (w j)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (small w hw) (by linarith))
  have mgf : (∑ w : J→G, exp (-s*∑ j,f j (w j))) ≤ Fintype.card (J→G)*exp (b*M) := by
    calc
      _ = ∑ w : J→G,∏ j,exp (-s*f j (w j)) := by simp only [mul_sum,Real.exp_sum]
      _ = ∏ j : J,∑ g : G,exp (-s*f j g) := (Fintype.prod_sum (fun j (g : G) => exp (-s*f j g))).symm
      _ ≤ ∏ j : J,(Fintype.card G:ℝ)*exp (b*μ j) := prod_le_prod
        (fun j _ => sum_nonneg fun g _ => (exp_pos _).le)
        (fun j _ => row_negative_moment (f j) (pos j) ss (mean j) (second j))
      _ = _ := by simp only [prod_mul_distrib,←Real.exp_sum,prod_const,card_univ,←mul_sum,
        Fintype.card_fun,Nat.cast_pow,M]
  have rel := (sum_le_sum each).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun _ _ _ => (exp_pos _).le)).trans mgf)
  simp only [sum_const,nsmul_eq_mul] at rel
  apply (mul_le_mul_iff_of_pos_right (exp_pos (-s*(M-δ)))).mp
  apply rel.trans_eq
  rw [mul_assoc,←exp_add]
  congr 2
  dsimp only [b,M]
  ring

#print axioms row_negative_moment
#print axioms summed_lower_tail
end
end Erdos722.BlockRefinements
