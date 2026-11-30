import Green53MaskTrialMass
import Green53MaskCandidateMoments
import Green53SubspaceChannelCounts

/-! # Grouping the second moment by the image of the difference of two quotient maps -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

noncomputable def mask_product {d K : ℕ} (S : Fin K→Finset (Cube d)) (H : Submodule F (Cube d)) : ℝ :=
  ∏ i,overlap_energy (S i) H

def balanced_product {K : ℕ} (S : Fin K→Finset (Cube K)) : Prop :=
  ∀ H : Submodule F (Cube K),(Fintype.card (Cube K):ℝ)*Fintype.card H*mask_product S H≤1

theorem normalized_term {P M h : ℝ} (ph : 0≤P) (mh : 1≤M*h) (budget : M*h*P≤1) {l n : ℕ}
    (le : l≤n) : M^l*h^l*P^n≤1 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le le
  have small : P≤1 := (by nlinarith only [mul_nonneg ph (sub_nonneg.mpr mh)] : P≤M*h*P).trans budget
  have non : 0≤M*h*P := mul_nonneg (by linarith) ph
  calc
    _ = (M*h*P)^l*P^v := by rw [pow_add]; simp only [mul_pow]; ring
    _ ≤ 1*1 := mul_le_mul (pow_le_one₀ non budget) (pow_le_one₀ ph small) (pow_nonneg ph _) (by norm_num)
    _ = _ := by norm_num

theorem critical_second {n l K : ℕ} (le : l≤n) (S : Fin K→Finset (Cube K))
    (e : Cube n≃ₗ[F] Cube K×Cube l) (bal : balanced_product S) :
    (∑ f : Fin l→Cube K,∑ g : Fin l→Cube K,mass (fun b => frame_test S e f b ∧ frame_test S e g b))
      ≤ 4^K*Fintype.card (Submodule F (Cube K)) := by
  classical
  let M : ℝ := Fintype.card (Cube K)
  let E := mask_product S
  have pos (H) : 0≤E H := by dsimp [E,mask_product,overlap_energy]; positivity
  have one (H : Submodule F (Cube K)) : M^l*(Fintype.card H:ℝ)^l*(E H)^n≤1 := by
    apply normalized_term (pos H) _ (bal H) le
    have h : 1≤(Fintype.card H:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card H)
    have m : 1≤M := by dsimp [M]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Cube K))
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr m)]
  have byF (f : Fin l→Cube K) :
      (∑ g : Fin l→Cube K,mass (fun b => frame_test S e f b ∧ frame_test S e g b))≤
      4^K*(∑ H : Submodule F (Cube K),(Fintype.card H:ℝ)^l*(E H)^n) := by
    calc
      _ ≤ ∑ g : Fin l→Cube K,(4:ℝ)^K*(E (offset f g).range)^n := sum_le_sum fun g _ => frame_test_joint S e f g
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (group_sum f (fun H => (E H)^n) (fun H => pow_nonneg (pos H) _)) (by positivity)
  have total := sum_le_sum (s:=(univ:Finset (Fin l→Cube K))) (fun f _ => byF f)
  simp only [sum_const,card_univ,Fintype.card_pi,prod_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at total
  apply total.trans
  calc
    _ = (4:ℝ)^K * (∑ H : Submodule F (Cube K), M^l*(Fintype.card H:ℝ)^l*(E H)^n) := by
      simp only [mul_assoc,←mul_sum]
      simp [M,Fintype.card_pi,mul_left_comm]
    _ ≤ (4:ℝ)^K * (∑ _H : Submodule F (Cube K),(1:ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun H _ => one H) (by positivity)
    _ = _ := by simp

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.mask_product
#print axioms Green53CriticalPairCodimension.balanced_product
#print axioms Green53CriticalPairCodimension.normalized_term
#print axioms Green53CriticalPairCodimension.critical_second
