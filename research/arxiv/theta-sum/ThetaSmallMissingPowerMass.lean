import ThetaDisjointPrimeCofactors
import ThetaMissingPrimePowers

/-! Smaller omitted prime powers have negligible aggregate weight at the lcm cutoff. -/
namespace Arxiv.«2501.03234».ThetaSmallMissingPowerMass
open Finset Filter Topology Real ThetaAllConductorEnergy ThetaConductorTailMeanTransfer
open ThetaConductorPowerLimits ThetaMissingPrimePowers ThetaPrimeDivisibleMass
noncomputable section

theorem majorant : ∃ B : ℝ,0<B ∧ ∀ n : ℕ,energy n ≤ B*(1/(n:ℝ)^2) := by
  obtain ⟨_,C,_,hC,H⟩ := ThetaAllConductorEnergy.original
  refine ⟨C+energy 1,add_pos_of_pos_of_nonneg hC (energy_nonneg 1),?_⟩
  intro n
  by_cases h : n=1
  · simp [h,hC.le]
  by_cases ho : Odd n
  · have Hn := (H n ho (by have := ho.pos;omega)).2
    have L := mul_le_mul_of_nonneg_right (show C ≤ C+energy 1 by linarith only [energy_nonneg 1]) (by positivity : 0 ≤ 1/(n:ℝ)^2)
    exact Hn.trans (by simpa only [div_eq_mul_inv,one_mul] using L)
  · rw [even_zero ho]
    exact mul_nonneg (add_nonneg hC.le (energy_nonneg 1)) (by positivity)

theorem multiple_majorant : ∃ B : ℝ,0<B ∧ ∀ p : ℕ,0<p → multipleMass p ≤ B/(p:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := majorant
  let Z := ∑' n : ℕ,1/(n:ℝ)^2
  have hn : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  refine ⟨C*(1+Z),mul_pos hC (by linarith),?_⟩
  intro p hp
  have B (n : ℕ) : energy (n*p) ≤ (C/(p:ℝ)^2)*(1/(n:ℝ)^2) := (H (n*p)).trans_eq (by push_cast;ring)
  have E := (finite_mass hp).tsum_le_tsum B (reciprocal.mul_left (C/(p:ℝ)^2))
  rw [tsum_mul_left] at E
  change multipleMass p ≤ C/(p:ℝ)^2*Z at E
  have c : 0 ≤ C/(p:ℝ)^2 := by positivity
  linarith only [E,c,show C*(1+Z)/(p:ℝ)^2=C/(p:ℝ)^2+C/(p:ℝ)^2*Z by ring]

def weight (p : ℕ) := 1/(p:ℝ)^(3/2:ℝ)
theorem weights : Summable weight := Real.summable_one_div_nat_rpow.mpr (by norm_num)

theorem power_weight {p Y : ℕ} (hp : p.Prime) (hY : 0<Y) (h : p ≤ Y) :
    1/(firstMissingPower Y p:ℝ)^2 ≤ ((Y:ℝ)^(5/4:ℝ))⁻¹*weight p := by
  let M := firstMissingPower Y p
  have h₁ : (Y:ℝ) ≤ M := by exact_mod_cast (missing_large (Y:=Y) hp).le
  have e : 1 ≤ p.log Y := Nat.log_pos hp.one_lt h
  have a : p^2 ≤ M := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ p.log Y+1)
  have b : (p:ℝ)^2 ≤ M := by exact_mod_cast a
  have c := rpow_le_rpow (Nat.cast_nonneg Y) h₁ (by norm_num : (0:ℝ) ≤ 5/4)
  have d := rpow_le_rpow (sq_nonneg (p:ℝ)) b (by norm_num : (0:ℝ) ≤ 3/4)
  have z := mul_le_mul c d (rpow_nonneg (sq_nonneg _) _) (rpow_nonneg (Nat.cast_nonneg _) _)
  have T : (Y:ℝ)^(5/4:ℝ)*(p:ℝ)^(3/2:ℝ) ≤ (M:ℝ)^2 := by
    rw [←rpow_add (Nat.cast_pos.mpr (hY.trans (missing_large (Y:=Y) hp)) : (0:ℝ)<M)] at z
    rwa [←rpow_natCast (p:ℝ) 2,←rpow_mul (Nat.cast_nonneg _),
      show ((2:ℕ):ℝ)*(3/4)=3/2 by norm_num,show (5/4:ℝ)+3/4=2 by norm_num,rpow_two] at z
  have V := one_div_le_one_div_of_le (mul_pos (rpow_pos_of_pos (Nat.cast_pos.mpr hY) _) (rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)) T
  simpa only [weight,one_div,mul_inv_rev,mul_comm] using V

theorem budget : ∃ E : ℝ,0 ≤ E ∧ ∀ {Y : ℕ},0<Y → ∀ s : Finset ℕ,(∀ p∈s,p.Prime ∧ p ≤ Y) →
    ∑ p∈s,multipleMass (firstMissingPower Y p) ≤ E/(Y:ℝ)^(5/4:ℝ) := by
  obtain ⟨B,hB,H⟩ := multiple_majorant
  let Z := ∑' n : ℕ,weight n
  have hZ : 0 ≤ Z := tsum_nonneg (fun n => by unfold weight;positivity)
  refine ⟨B*Z,mul_nonneg hB.le hZ,?_⟩
  intro Y hY s hs
  have a p (hp : p∈s) := power_weight (hs p hp).1 hY (hs p hp).2
  calc
    _ ≤ ∑ p∈s,(B*((Y:ℝ)^(5/4:ℝ))⁻¹)*weight p := by
      apply sum_le_sum;intro p hp
      have e := H (firstMissingPower Y p) (hY.trans (missing_large (hs p hp).1))
      have b := mul_le_mul_of_nonneg_left (a p hp) hB.le
      exact e.trans (by simpa only [div_eq_mul_inv,one_mul,mul_assoc] using b)
    _ = (B*((Y:ℝ)^(5/4:ℝ))⁻¹)*∑ p∈s,weight p := (mul_sum ..).symm
    _ ≤ _ := by
      have V := mul_le_mul_of_nonneg_left (weights.sum_le_tsum s (fun n _ => by unfold weight;positivity)) (by positivity : 0 ≤ B*((Y:ℝ)^(5/4:ℝ))⁻¹)
      change _ ≤ B*Z/(Y:ℝ)^(5/4:ℝ)
      exact V.trans_eq (show (B*((Y:ℝ)^(5/4:ℝ))⁻¹)*Z=B*Z/(Y:ℝ)^(5/4:ℝ) by ring)

#print axioms majorant
#print axioms multiple_majorant
#print axioms power_weight
#print axioms budget
end
end Arxiv.«2501.03234».ThetaSmallMissingPowerMass
