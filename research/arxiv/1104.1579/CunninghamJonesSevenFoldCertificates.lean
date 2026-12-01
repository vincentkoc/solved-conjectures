import CunninghamJonesFoldedPrefixSearch

/-! Quotient budgets excluding seven reduced periods. The quotient at
period 24 depends on the center. Each finite test is reduced by the kernel. -/

namespace CunninghamChain.CyclicJones.SmoothFold
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def subquotient (d c : ℕ) : ℕ :=
  if d=24 ∧ (c=9 ∨ c=21) then 12 else d

def markCount : ℕ → ℕ
  | 9 => 19
  | 15 => 13
  | 20 => 20
  | 24 => 21
  | _ => 1

def certified (d : ℕ) := d=9 ∨ d=15 ∨ d=20 ∨ d=24 ∨ d=25 ∨ d=27 ∨ d=32

theorem subquotient_dvd (d c : ℕ) : subquotient d c∣d := by
  unfold subquotient
  split_ifs with h
  · rw [h.1];decide
  · exact dvd_refl _

private theorem nine_0 : kills 9 9 0 19=true := by decide +kernel
private theorem nine_1 : kills 9 9 1 19=true := by decide +kernel
private theorem nine_2 : kills 9 9 2 19=true := by decide +kernel
private theorem nine_3 : kills 9 9 3 19=true := by decide +kernel
private theorem nine_4 : kills 9 9 4 19=true := by decide +kernel
private theorem nine_5 : kills 9 9 5 19=true := by decide +kernel
private theorem nine_6 : kills 9 9 6 19=true := by decide +kernel
private theorem nine_7 : kills 9 9 7 19=true := by decide +kernel
private theorem nine_8 : kills 9 9 8 19=true := by decide +kernel
private theorem test_9 (c : Fin 9) : kills 9 (subquotient 9 c.val) c.val (markCount 9)=true := by
  fin_cases c
  · exact nine_0
  · exact nine_1
  · exact nine_2
  · exact nine_3
  · exact nine_4
  · exact nine_5
  · exact nine_6
  · exact nine_7
  · exact nine_8

private theorem test_15 : ∀ c : Fin 15, kills 15 (subquotient 15 c.val) c.val (markCount 15)=true := by decide +kernel

private theorem test_20 : ∀ c : Fin 20, kills 20 (subquotient 20 c.val) c.val (markCount 20)=true := by decide +kernel

private theorem test_24 : ∀ c : Fin 24, kills 24 (subquotient 24 c.val) c.val (markCount 24)=true := by decide +kernel

private theorem test_25 : ∀ c : Fin 25, kills 25 (subquotient 25 c.val) c.val (markCount 25)=true := by decide +kernel

private theorem test_27 : ∀ c : Fin 27, kills 27 (subquotient 27 c.val) c.val (markCount 27)=true := by decide +kernel

private theorem test_32 : ∀ c : Fin 32, kills 32 (subquotient 32 c.val) c.val (markCount 32)=true := by decide +kernel

theorem certificate {d : ℕ} (good : certified d) (c : Fin d) :
    kills d (subquotient d c.val) c.val (markCount d)=true := by
  rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test_9 c
  · exact test_15 c
  · exact test_20 c
  · exact test_24 c
  · exact test_25 c
  · exact test_27 c
  · exact test_32 c

#print axioms certificate
end CunninghamChain.CyclicJones.SmoothFold
