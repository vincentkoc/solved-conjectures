import Mathlib

/-! # The weight of an oriented cut in a random row subset -/

open Finset
open scoped Classical

namespace Green26RowCutWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def load (T : Finset ι) : ℕ := 2^#T * 4^#Tᶜ

theorem total : ∑ T : Finset ι, load T = 6 ^ Fintype.card ι := by
  simpa [load] using (Fintype.prod_add (fun _ : ι => (2:ℕ)) (fun _ => 4)).symm

theorem cut (i j : ι) (hij : i ≠ j) :
    9 * (∑ T : Finset ι, if i ∈ T ∧ j ∉ T then load T else 0) =
      2 * 6 ^ Fintype.card ι := by
  classical
  let a (r : ι) : ℕ := if r = j then 0 else 2
  let b (r : ι) : ℕ := if r = i then 0 else 4
  have summand (T : Finset ι) :
      (∏ r ∈ T, a r) * ∏ r ∈ Tᶜ, b r =
        if i ∈ T ∧ j ∉ T then load T else 0 := by
    by_cases hj : j ∈ T
    · have ha : ∏ r ∈ T, a r = 0 := Finset.prod_eq_zero hj (by simp [a])
      simp [hj,ha]
    · have ha : ∏ r ∈ T, a r = 2^#T := by
        apply Eq.trans (prod_congr rfl (g := fun _ => (2:ℕ)) (fun r hr => ?_)) (by simp)
        simp [a,ne_of_mem_of_not_mem hr hj]
      by_cases hi : i ∈ T
      · have hb : ∏ r ∈ Tᶜ, b r = 4^#Tᶜ := by
          apply Eq.trans (prod_congr rfl (g := fun _ => (4:ℕ)) (fun r hr => ?_)) (by simp)
          simp [b,ne_of_mem_of_not_mem hr (notMem_compl.mpr hi)]
        simp [hi,hj,ha,hb,load]
      · have hb : ∏ r ∈ Tᶜ, b r = 0 := Finset.prod_eq_zero (mem_compl.mpr hi) (by simp [b])
        simp [hi,hb]
  have hs := Fintype.prod_add a b
  simp_rw [summand] at hs
  rw [← hs]
  have hc : (6:ℕ) ^ Fintype.card ι = ∏ _r : ι, (6:ℕ) := by simp
  rw [hc,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun _ => (6:ℕ)) (mem_univ i)]
  have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [← mul_prod_erase _ _ hj,← mul_prod_erase _ (fun _ => (6:ℕ)) hj]
  have he : ∏ r ∈ (univ.erase i).erase j, (a r+b r) =
      ∏ _r ∈ ((univ : Finset ι).erase i).erase j, (6:ℕ) := by
    apply prod_congr rfl
    intro r hr
    have h := mem_erase.mp hr
    simp [a,b,h.1,(mem_erase.mp h.2).1]
  rw [he]
  simp [a,b,hij,hij.symm]
  ring

end Green26RowCutWeights

#print axioms Green26RowCutWeights.total
#print axioms Green26RowCutWeights.cut
