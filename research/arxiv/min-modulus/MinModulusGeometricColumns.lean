import MinModulusCriticalSpan

/-! Geometric column weights give a uniform count for a missed pattern on each row-sum fiber. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset

abbrev Column (r n : ℕ) := Fin r → Fin (n+1)
abbrev Table (r n : ℕ) := Fin n → Column r n

def Balanced {r n : ℕ} (T : Table r n) : Prop := ∀ i, ∑ j, (T j i).val = n

noncomputable def cellWeight (v : ℕ) : ℝ := (1/2 : ℝ)^(v+1)

noncomputable def columnWeight {r n : ℕ} (a : Column r n) : ℝ := ∏ i, cellWeight (a i).val

theorem cell_sum (m : ℕ) : ∑ i : Fin m, cellWeight i.val = 1 - (1/2 : ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin m, cellWeight i.val) + cellWeight m = _
    rw [ih, cellWeight, pow_succ]
    ring

theorem column_sum {r n : ℕ} : ∑ a : Column r n, columnWeight a ≤ 1 := by
  unfold columnWeight
  rw [← Fintype.prod_sum (fun (_ : Fin r) (v : Fin (n+1)) => cellWeight v.val)]
  simp only [cell_sum, prod_const, card_univ, Fintype.card_fin]
  apply pow_le_one₀
  · have h : (1/2 : ℝ)^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have h : 0 ≤ (1/2 : ℝ)^(n+1) := by positivity
    linarith

theorem balanced_weight {r n : ℕ} (T : Table r n) (h : Balanced T) :
    ∏ j, columnWeight (T j) = (1/2 : ℝ)^(2*n*r) := by
  have sums (i : Fin r) : ∑ j, (T j i).val = n := h i
  simp only [columnWeight, cellWeight]
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, sums]
  ring_nf

theorem pattern_mass {r n : ℕ} (a : Column r n) (h : ∀ i, (a i).val ≤ 3) :
    (1/2 : ℝ)^(4*r) ≤ columnWeight a := by
  simp only [columnWeight, cellWeight, prod_pow_eq_pow_sum]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ _i : Fin r, 4 := sum_le_sum (fun i _ => by have := h i; omega)
    _ = _ := by simp [Nat.mul_comm]

noncomputable def missed {r n : ℕ} (a : Column r n) : Finset (Table r n) := by
  classical exact univ.filter fun T => Balanced T ∧ ∀ j, T j ≠ a

theorem missed_bound {r n : ℕ} (a : Column r n) (ha : ∀ i, (a i).val ≤ 3) :
    ((missed a).card : ℝ) * (1/2 : ℝ)^(2*n*r) ≤ (1 - (1/2 : ℝ)^(4*r))^n := by
  classical
  let S := (univ : Finset (Column r n)).erase a
  have hs : missed a ⊆ Fintype.piFinset (fun _ : Fin n => S) := by
    intro T hT
    obtain ⟨_,hn⟩ := (mem_filter.mp (show T ∈ univ.filter _ from hT)).2
    exact Fintype.mem_piFinset.mpr fun j => mem_erase.mpr ⟨hn j, mem_univ _⟩
  have nonneg (c : Column r n) : 0 ≤ columnWeight c := by
    unfold columnWeight cellWeight
    positivity
  have hmass : ∑ c ∈ S, columnWeight c ≤ 1 - (1/2 : ℝ)^(4*r) := by
    have eq := sum_erase_add (univ : Finset (Column r n)) columnWeight (mem_univ a)
    change ∑ c ∈ S, columnWeight c + columnWeight a = _ at eq
    linarith [column_sum (r:=r) (n:=n), pattern_mass a ha]
  calc
    _ = ∑ T ∈ missed a, ∏ j, columnWeight (T j) := by
      rw [sum_congr rfl (fun T hT => balanced_weight T (mem_filter.mp (show T ∈ univ.filter _ from hT)).2.1)]
      simp
    _ ≤ ∑ T ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ j, columnWeight (T j) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => prod_nonneg fun _ _ => nonneg _
    _ = (∑ c ∈ S, columnWeight c)^n := (sum_pow' S columnWeight n).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => nonneg _) hmass n

#print axioms Arxiv.«2607.08366».CriticalProfiles.cell_sum
#print axioms Arxiv.«2607.08366».CriticalProfiles.column_sum
#print axioms Arxiv.«2607.08366».CriticalProfiles.balanced_weight
#print axioms Arxiv.«2607.08366».CriticalProfiles.pattern_mass
#print axioms Arxiv.«2607.08366».CriticalProfiles.missed_bound

end Arxiv.«2607.08366».CriticalProfiles
