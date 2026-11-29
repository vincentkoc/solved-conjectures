import ThetaOddHyperbolaLattice
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Finite Möbius inversion for primitive positive odd pairs under a hyperbola. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace Arxiv.«2501.03234».ThetaOddHyperbolaSieve
open ThetaOddHyperbolaLattice ThetaOddHyperbolaCount ThetaHardyExtremeCutoff

def coeff (k : ℕ) : ℝ := if k%2=1 then (moebius k:ℤ) else 0

lemma divisor_sum (n : ℕ) : (∑ k∈n.divisors,(moebius k:ℤ))=if n=1 then 1 else 0 := by
  rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]

lemma gcd_filter {H a b : ℕ} (hz : (a,b)∈box H) :
    ((Icc 1 H).filter fun k => k∣a ∧ k∣b)=(a.gcd b).divisors := by
  obtain ⟨ha,hb,hp⟩ := box_iff.mp hz
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have gp := Nat.gcd_pos_of_pos_left b ap
  ext k
  rw [mem_filter,Nat.mem_divisors,mem_Icc,Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h,gp.ne'⟩
  · rintro ⟨⟨da,db⟩,_⟩
    have kp := Nat.pos_of_dvd_of_pos da ap
    exact ⟨⟨kp,(Nat.le_of_dvd ap da).trans ((Nat.le_mul_of_pos_right _ bp).trans hp)⟩,da,db⟩

theorem identity (H : ℕ) :
    ((labels H).card:ℝ)=∑ k∈Icc 1 H,coeff k*(raw (H/(k*k)):ℝ) := by
  have aux : ((labels H).card:ℝ)=∑ z∈box H,∑ k∈Icc 1 H,
      if k∣z.1 ∧ k∣z.2 then ((moebius k:ℤ):ℝ) else 0 := by
    rw [primitive,card_eq_sum_ones,Nat.cast_sum,sum_filter]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hz
    rw [←sum_filter,gcd_filter hz,←Int.cast_sum,divisor_sum]
    simp only [Nat.Coprime]
    split_ifs <;> norm_num
  rw [aux,sum_comm]
  apply sum_congr rfl
  intro k hk
  calc
    _ = ∑ _z∈subbox H k,((moebius k:ℤ):ℝ) := by rw [subbox,sum_filter]
    _ = coeff k*(raw (H/(k*k)):ℝ) := by
      by_cases ho : k%2=1
      · simp [coeff,ho,subbox_card ho,mul_comm]
      · simp [coeff,ho,even_empty ho]

lemma bound (k : ℕ) : |coeff k|≤1 := by
  unfold coeff
  split_ifs
  · exact_mod_cast (abs_moebius_le_one (n:=k))
  · norm_num

#print axioms identity
#print axioms bound
end Arxiv.«2501.03234».ThetaOddHyperbolaSieve
