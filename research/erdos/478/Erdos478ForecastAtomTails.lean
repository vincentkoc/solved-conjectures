import Erdos478ForecastAtoms

/-! # The rare-answer tail cut for a finite forecast list -/

namespace Erdos478.ForecastAtoms
open Finset
open scoped Classical
noncomputable section

theorem rate_nonneg (l : ℕ) : 0 ≤ rate l := inv_nonneg.mpr (Nat.cast_nonneg l)

theorem rate_le_one (l : ℕ) : rate l ≤ 1 := by
  cases l with
  | zero => simp [rate]
  | succ l => exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le l)))

theorem atom_nonneg (s t : Finset ℕ) : 0≤atom s t := by
  apply prod_nonneg
  intro j _
  split_ifs
  · exact rate_nonneg _
  · exact sub_nonneg.mpr (rate_le_one _)

theorem rare_atom {s t : Finset ℕ} (sub : t⊆s) {b : ℝ} (non : 0≤b) (one : b≤1)
    (rates : ∀ l∈s, rate l≤b) {m : ℕ} (many : m≤t.card) : atom s t ≤ b^m := by
  calc
    atom s t ≤ ∏ l∈s, if l∈t then b else 1 := by
      apply prod_le_prod
      · intro l _
        split_ifs
        · exact rate_nonneg _
        · exact sub_nonneg.mpr (rate_le_one _)
      · intro l hl
        split_ifs
        · exact rates l hl
        · exact sub_le_self _ (rate_nonneg _)
    _ = b^t.card := by
      rw [← prod_filter]
      have eq : s.filter (·∈t)=t := by ext; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)
      rw [eq,prod_const]
    _ ≤ _ := pow_le_pow_of_le_one non one many

def below (s : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ t ∈ s.powerset.filter (fun t => t.card < m), atom s t

theorem tail_cut (s : Finset ℕ) (n m : ℕ) {b : ℝ} (non : 0≤b) (one : b≤1)
    (rates : ∀ l∈s, rate l≤b) : best s n ≤ below s m + (n:ℝ)*b^m := by
  obtain ⟨f,hf,cf,ef⟩ := attains s n
  let low := f.filter (fun t => t.card < m)
  let high := f.filter (fun t => ¬ t.card < m)
  have lsum : (∑ t∈low,atom s t) ≤ below s m := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hf)
    exact fun t _ _ => atom_nonneg s t
  have hsum : (∑ t∈high,atom s t) ≤ (n:ℝ)*b^m := by
    calc
      _ ≤ ∑ _t∈high,b^m := by
        apply sum_le_sum
        intro t ht
        obtain ⟨inF,large⟩ := mem_filter.mp ht
        exact rare_atom (mem_powerset.mp (hf inF)) non one rates (le_of_not_gt large)
      _ = (high.card : ℝ)*b^m := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (filter_subset _ _)).trans cf)
        (pow_nonneg non _)
  rw [ef,← sum_filter_add_sum_filter_not f (fun t => t.card < m)]
  exact add_le_add lsum hsum

#print axioms rare_atom
#print axioms tail_cut
end
end Erdos478.ForecastAtoms
