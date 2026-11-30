import MinModulusQuotientSpectrum
/-! An order-three character gives an exact exponential deficit from the exterior residues in its kernel. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem cube_factor {z : ℂ} (cube : z^3=1) :
    ‖1+z‖ = if z=1 then 2 else 1 := by
  classical
  by_cases one : z=1
  · simp [one];norm_num
  rw [if_neg one]
  have prod : (z-1)*(z^2+z+1)=0 := by linear_combination cube
  have p := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr one)
  have E : 1+z= -(z^2) := by linear_combination p
  have normCube := congrArg norm cube
  rw [norm_pow,norm_one] at normCube
  have unit : ‖z‖=1 := by
    have factor : (‖z‖-1)*(‖z‖^2+‖z‖+1)=0 := by linear_combination normCube
    have pos : 0 < ‖z‖^2+‖z‖+1 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right pos.ne')
  rw [E,norm_neg,norm_pow,unit,one_pow]

theorem ternary_deficit {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) (dense : kernelSize φ < 2*2^B.card)
    (χ : AddChar K ℂ) (nontrivial : χ≠0) (order : ∀ y,(χ y)^3=1) :
    2^(exterior A B).card + 2^((exterior A B).filter fun x => χ (φ x)=1).card ≤ Fintype.card K := by
  classical
  let E := exterior A B
  have H := spectral_deficit v ha sub φ inside dense χ nontrivial
  have V : ‖∏ x∈E,(1+χ (φ x))‖=(2:ℝ)^(E.filter (fun x => χ (φ x)=1)).card := by
    rw [norm_prod]
    calc
      (∏ x∈E,‖1+χ (φ x)‖) = ∏ x∈E,if χ (φ x)=1 then (2:ℝ) else 1 :=
        prod_congr rfl (fun x _ => cube_factor (order (φ x)))
      _ = _ := by rw [←prod_filter,prod_const]
  change ‖∏ x∈E,(1+χ (φ x))‖ ≤ (Fintype.card K:ℝ)-2^E.card at H
  rw [V] at H
  have R : (2:ℝ)^E.card+2^(E.filter (fun x => χ (φ x)=1)).card ≤ Fintype.card K := by linarith
  exact_mod_cast R

#print axioms Arxiv.«2607.08366».SubgroupPacking.cube_factor
#print axioms Arxiv.«2607.08366».SubgroupPacking.ternary_deficit
end Arxiv.«2607.08366».SubgroupPacking
