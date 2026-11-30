import Green3OpenProductIntervals

/-! # Counting geometric mesh points in each component -/

namespace Green3ComponentMeshCounts

open Finset Set Green3OpenProductIntervals

theorem span {A : Set ℝ} (free : ProductFree A) {q : ℝ} (hq : 0<q) (one : q≤1)
    {a : ℕ} (hit : q^a∈A) {l h : ℝ} (sub : Set.Ioo l h⊆A) {T : Finset ℕ}
    (inside : ∀ j∈T,q^j∈Set.Ioo l h) : T.card≤a := by
  by_cases non : T.Nonempty
  · let m := T.min' non
    have hm : m∈T := T.min'_mem non
    have all : T⊆Finset.Ico m (m+a) := by
      intro j hj
      refine Finset.mem_Ico.mpr ⟨T.min'_le _ hj,?_⟩
      by_contra! le
      have upper := pow_le_pow_of_le_one hq.le one (show m≤m+a by omega)
      have lower := pow_le_pow_of_le_one hq.le one le
      have middle : q^(m+a)∈Set.Ioo l h := ⟨((inside _ hj).1.trans_le lower),
        upper.trans_lt (inside _ hm).2⟩
      exact free _ (sub (inside _ hm)) _ hit (by rw [←pow_add]; exact sub middle)
    simpa using Finset.card_le_card all
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

theorem count {k : ℕ} (l h : Fin k → ℝ) {A : Set ℝ} (union : A=⋃ i,Set.Ioo (l i) (h i))
    (free : ProductFree A) {q : ℝ} (hq : 0<q) (one : q≤1) {a : ℕ} (hit : q^a∈A)
    (T : Finset ℕ) (inside : ∀ j∈T,q^j∈A) : T.card≤k*a := by
  classical
  let V := fun i : Fin k => T.filter fun j => q^j∈Set.Ioo (l i) (h i)
  have bound (i) : (V i).card≤a := span free hq one hit
    (union ▸ Set.subset_iUnion (fun i => Set.Ioo (l i) (h i)) i)
    (fun j hj => (mem_filter.mp hj).2)
  have sub : T⊆univ.biUnion V := by
    intro j hj
    have h := inside j hj
    rw [union] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hj,hi⟩⟩
  calc T.card ≤ (univ.biUnion V).card := card_le_card sub
       _ ≤ ∑ i : Fin k,(V i).card := card_biUnion_le
       _ ≤ ∑ _ : Fin k,a := sum_le_sum fun i _ => bound i
       _ = _ := by simp

end Green3ComponentMeshCounts

#print axioms Green3ComponentMeshCounts.count
