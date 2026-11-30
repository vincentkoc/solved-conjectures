import MaxwellGapExistence

/-! # Classification by the successive gaps between distinct ordered charges -/

open Finset Set
namespace Arxiv.«2607.27197».CollinearMaxwell

lemma gap_partition {n : ℕ} {s : Fin (n+1) → ℝ} (hs : StrictMono s) (i : Fin n)
    (k : Fin (n+1)) : s k ≤ s i.castSucc ∨ s i.succ ≤ s k := by
  by_cases h : k ≤ i.castSucc
  · exact Or.inl (hs.monotone h)
  · apply Or.inr (hs.monotone _)
    change i.val + 1 ≤ k.val
    change ¬ k.val ≤ i.val at h
    omega

lemma unique_scalar_gap {n : ℕ} (q s : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : StrictMono s) (i : Fin n) :
    ∃! t, t ∈ Ioo (s i.castSucc) (s i.succ) ∧ lineField q s t = 0 := by
  obtain ⟨a,ha,haz⟩ := exists_gap_zero q s hs.injective i.castSucc i.succ
    (hs Fin.castSucc_lt_succ) (hq _) (hq _) (gap_partition hs i)
  refine ⟨a,⟨ha,haz⟩,?_⟩
  rintro b ⟨hb,hbz⟩
  have noTwo {x y : ℝ} (hxy : x < y) (hx : x ∈ Ioo (s i.castSucc) (s i.succ))
      (hy : y ∈ Ioo (s i.castSucc) (s i.succ)) (ex : lineField q s x = 0)
      (ey : lineField q s y = 0) : False := by
    obtain ⟨k,hk,hk'⟩ := charge_between_zeros (Nat.succ_pos n) hq hxy ex ey
    rcases gap_partition hs i k with hk₁ | hk₂
    · exact (not_lt_of_ge (hk.trans hk₁)) hx.1
    · exact (not_lt_of_ge (hk₂.trans hk')) hy.2
  rcases lt_trichotomy b a with h | h | h
  · exact (noTwo h hb ha hbz haz).elim
  · exact h
  · exact (noTwo h ha hb haz hbz).elim

lemma zero_straddled {n : ℕ} (q s : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i) {t : ℝ}
    (ht : ∀ i, t ≠ s i) (hz : lineField q s t = 0) : (∃ i, s i < t) ∧ ∃ i, t < s i := by
  constructor
  · by_contra! h
    have neg : lineField q s t < 0 := by
      apply sum_neg
      · intro i _
        have hi := lt_of_le_of_ne (h i) (ht i)
        rw [field_term_left hi]
        exact neg_lt_zero.mpr (div_pos (hq i) (sq_pos_of_pos (sub_pos.mpr hi)))
      · exact univ_nonempty
    linarith
  · by_contra! h
    have pos : 0 < lineField q s t := by
      apply sum_pos
      · intro i _
        have hi := lt_of_le_of_ne (h i) (ht i).symm
        rw [field_term_right hi]
        exact div_pos (hq i) (sq_pos_of_pos (sub_pos.mpr hi))
      · exact univ_nonempty
    linarith

lemma covering_gap {n : ℕ} (s : Fin (n+1) → ℝ) (hs : StrictMono s) {t : ℝ}
    (ht : ∀ i, t ≠ s i) (hl : ∃ i, s i < t) (hr : ∃ i, t < s i) :
    ∃ i : Fin n, t ∈ Ioo (s i.castSucc) (s i.succ) := by
  let L := univ.filter fun i => s i < t
  have hL : L.Nonempty := by obtain ⟨i,hi⟩ := hl; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k := L.max' hL
  have hk : s k < t := (mem_filter.mp (max'_mem L hL)).2
  obtain ⟨j,hj⟩ := hr
  have hkj : k < j := hs.lt_iff_lt.mp (hk.trans hj)
  have hkn : k.val < n := by have := j.isLt; change k.val < j.val at hkj; omega
  let i : Fin n := ⟨k.val,hkn⟩
  have he : i.castSucc = k := Fin.ext rfl
  refine ⟨i,he.symm ▸ hk,lt_of_not_ge ?_⟩
  intro h
  have hm : i.succ ∈ L := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne h (ht _).symm⟩
  have hb := le_max' L i.succ hm
  change i.val + 1 ≤ k.val at hb
  dsimp [i] at hb
  omega

#print axioms Arxiv.«2607.27197».CollinearMaxwell.gap_partition
#print axioms Arxiv.«2607.27197».CollinearMaxwell.unique_scalar_gap
#print axioms Arxiv.«2607.27197».CollinearMaxwell.zero_straddled
#print axioms Arxiv.«2607.27197».CollinearMaxwell.covering_gap
end Arxiv.«2607.27197».CollinearMaxwell
