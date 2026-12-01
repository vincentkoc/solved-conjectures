import Green51ReciprocalPowerCubeZeros

/-! # Finite losses from dependent cube directions -/

open scoped Pointwise

open Finset Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def badCount (K : Type*) [Field K] [CharP K 2] [Fintype K] (s : ℕ) : ℕ :=
  ∑ h : Fin s → K, if Green51ReciprocalCubes.numerator s h=0 then 1 else 0

theorem bad_step (s : ℕ) : badCount K (s+1) ≤ Fintype.card K*badCount K s+Fintype.card K^s*2^s := by
  classical
  unfold badCount
  rw [sum_directions,mul_sum]
  have extra : Fintype.card K^s*2^s = (∑ _h : Fin s → K,2^s) := by simp [Fintype.card_fun]
  rw [extra,←sum_add_distrib]
  apply sum_le_sum
  intro h _
  by_cases dep : Green51ReciprocalCubes.numerator s h=0
  · simp [Green51ReciprocalCubes.numerator,dep]
  · have count := regular_kernel_card s h dep
    change (univ.filter (fun a => subspaceMap s h a=0)).card=2^s at count
    simp [Green51ReciprocalCubes.numerator,dep,sum_boole,count]

theorem bad_bound (s : ℕ) : Fintype.card K*badCount K s ≤ (2^s-1)*Fintype.card K^s := by
  induction s with
  | zero => simp [badCount,Green51ReciprocalCubes.numerator]
  | succ s ih =>
    have pos : 1 ≤ (2:ℕ)^s := Nat.one_le_two_pow
    have count : (2:ℕ)^s-1+2^s=2^(s+1)-1 := by rw [pow_succ];omega
    calc Fintype.card K*badCount K (s+1) ≤ Fintype.card K*(Fintype.card K*badCount K s+Fintype.card K^s*2^s) :=
           Nat.mul_le_mul_left _ (bad_step _)
         _ ≤ Fintype.card K*((2^s-1)*Fintype.card K^s+Fintype.card K^s*2^s) :=
           Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)
         _ = _ := by rw [←count,pow_succ (Fintype.card K)];ring

noncomputable def zeroes (K : Type*) [Field K] [CharP K 2] [Fintype K] (j s : ℕ) : ℕ :=
  ∑ h : Fin s → K,(univ.filter (fun x => cubeSum (fun y : K => y⁻¹^j) s h x=0)).card

theorem power_zero_bound (j : ℕ) (pos : 0<j) (s : ℕ) :
    zeroes K j s ≤ ((2^s-1)*(j+1)+2^s)*Fintype.card K^s := by
  classical
  let C := (2^s-1)*j+2^s
  have count : zeroes K j s ≤ Fintype.card K*badCount K s + Fintype.card K^s*C := by
    rw [zeroes,badCount,mul_sum]
    have extra : Fintype.card K^s*C=(∑ _h : Fin s → K,C) := by simp [Fintype.card_fun]
    rw [extra,←sum_add_distrib]
    apply sum_le_sum
    intro h _
    by_cases dep : Green51ReciprocalCubes.numerator s h=0
    · simp only [dep,ite_true,mul_one]
      exact (card_filter_le ..).trans (by simp)
    · simpa only [dep,ite_false,mul_zero,zero_add] using regular_zeros j pos s h dep
  refine count.trans ((Nat.add_le_add_right (bad_bound s) _).trans_eq ?_)
  dsimp [C]
  ring

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.bad_step
#print axioms Green51ReciprocalPowers.bad_bound
#print axioms Green51ReciprocalPowers.power_zero_bound
