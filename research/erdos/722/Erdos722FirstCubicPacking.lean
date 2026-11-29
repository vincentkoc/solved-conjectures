import Erdos722CubicTowerPacking

/-! # A finite instance with pairwise overlap below fifteen hundredths of one percent -/
namespace Erdos722.BlockRefinements
open Finset Real Erdos722.RefinementPacking
noncomputable section

theorem cubic_first_packing :
    ∃ F : Finset (Finset (Finset (Fin 262145))),
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card=300239975153664) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin 262145),
        (H∩relabel g K).card≤433776238277) ∧
      2^786432≤F.card := by
  obtain ⟨F,design,sep,size⟩ := cubic_tower_packing 3 (by decide)
  change Finset (Finset (Finset (Fin 262145))) at F
  have choose : (262145:ℕ).choose 3=3002399751536640 := by
    have e := Nat.descFactorial_eq_factorial_mul_choose 262145 3
    norm_num [Nat.descFactorial_succ,Nat.factorial] at e
    omega
  have exactSize (H : Finset (Finset (Fin 262145))) (h : H∈F) : H.card=300239975153664 := by
    have e := (design H h).2
    change H.card*10=(262145:ℕ).choose 3 at e
    rw [choose] at e
    omega
  have gap : gapParameter 3^2=3/4 := by rw [gap_sq];norm_num
  have small : gapParameter 3 < (520030891430034:ℝ)/600479950307328 := by
    by_contra! bad
    have sq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤520030891430034/600479950307328) bad
    rw [←pow_two (gapParameter 3)] at sq
    rw [gap] at sq
    norm_num at sq
  have frac : relativeThreshold 3*300239975153664 < 433776238278 := by
    unfold relativeThreshold
    norm_num
    linarith only [small]
  change 2^(3*(4^3)^3)≤F.card at size
  rw [show 3*(4^3)^3=786432 by decide] at size
  refine ⟨F,fun H h => ⟨(design H h).1,exactSize H h⟩,?_,size⟩
  intro H h K k ne g
  have e := sep H h K k ne g
  rw [exactSize H h] at e
  have bd := e.trans frac
  exact Nat.le_of_lt_succ (by exact_mod_cast bd)

#print axioms cubic_first_packing
end
end Erdos722.BlockRefinements
