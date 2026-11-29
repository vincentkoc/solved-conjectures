import Green51PriorityAddress

/-! # Counting the addresses selected by a given priority row -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51PriorityAddress

abbrev Index (m : ℕ) := Fin (m+1)
abbrev Keys (m : ℕ) := Index m → Index m

noncomputable def lowSet {m : ℕ} (i : Index m) : Finset (Keys m) :=
  univ.filter (fun s => read s = i ∧ (s i).val < m)

noncomputable def raised {m : ℕ} (i : Index m) (s : ↥(lowSet i)) : Keys m :=
  Function.update s.val i ⟨(s.val i).val+1, by
    have h := (mem_filter.mp s.property).2.2
    omega⟩

theorem raised_peak {m : ℕ} (i : Index m) (s : ↥(lowSet i)) {j : Index m} (ne : j ≠ i) :
    raised i s j < raised i s i := by
  have h := maximal s.val j
  rw [(mem_filter.mp s.property).2.1] at h
  simp only [raised,Function.update_of_ne ne,Function.update_self]
  exact Nat.lt_succ_of_le h

theorem raised_injective {m : ℕ} (i : Index m) : Function.Injective (raised i) := by
  intro s t eq
  apply Subtype.ext
  funext j
  by_cases same : j=i
  · subst j
    have h := congrArg Fin.val (congrFun eq i)
    simp only [raised,Function.update_self] at h
    exact Fin.ext (by omega)
  · simpa only [raised,Function.update_of_ne same] using congrFun eq j

noncomputable def pack {m : ℕ} (i : Index m) (x : Index m × ↥(lowSet i)) : Keys m :=
  fun j => raised i x.2 ((Equiv.swap x.1 i) j)

theorem pack_read {m : ℕ} (i : Index m) (x : Index m × ↥(lowSet i)) : read (pack i x) = x.1 := by
  by_contra ne
  have moved : (Equiv.swap x.1 i) (read (pack i x)) ≠ i := by
    intro he
    exact ne ((Equiv.swap x.1 i).injective (he.trans (Equiv.swap_apply_left x.1 i).symm))
  have hi := raised_peak i x.2 moved
  have le := maximal (pack i x) x.1
  change raised i x.2 ((Equiv.swap x.1 i) x.1) ≤ _ at le
  rw [Equiv.swap_apply_left] at le
  exact (not_lt_of_ge le) hi

theorem pack_injective {m : ℕ} (i : Index m) : Function.Injective (pack i) := by
  rintro ⟨j,s⟩ ⟨k,t⟩ eq
  have jk : j=k := (pack_read i (j,s)).symm.trans ((congrArg read eq).trans (pack_read i (k,t)))
  subst k
  congr 1
  apply raised_injective
  funext l
  obtain ⟨y,hy⟩ := (Equiv.swap j i).surjective l
  simpa only [pack,hy] using congrFun eq y

theorem low_count {m : ℕ} (i : Index m) :
    (m+1)*(lowSet i).card ≤ (m+1)^(m+1) := by
  simpa [Index,Keys] using Fintype.card_le_of_injective _ (pack_injective i)

theorem row_count {m : ℕ} (i : Index m) :
    (m+1)*(univ.filter (fun s : Keys m => read s = i)).card ≤ 2*(m+1)^(m+1) := by
  let high := univ.filter (fun s : Keys m => s i = Fin.last m)
  have count : high.card = (m+1)^m := by
    simpa [high,Index] using Fintype.card_filter_piFinset_const_eq_of_mem
      (univ : Finset (Index m)) i (mem_univ (Fin.last m))
  have cover : univ.filter (fun s : Keys m => read s = i) ⊆ lowSet i ∪ high := by
    intro s hs
    have win := (mem_filter.mp hs).2
    by_cases small : (s i).val < m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,win,small⟩)
    · have eq : s i = Fin.last m := Fin.ext (by have := (s i).isLt;change (s i).val = m;omega)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have cards := Nat.mul_le_mul_left (m+1) ((card_le_card cover).trans (card_union_le _ _))
  rw [Nat.mul_add,count] at cards
  have h := low_count i
  have p : (m+1)*(m+1)^m = (m+1)^(m+1) := by rw [pow_succ,Nat.mul_comm]
  omega

end Green51PriorityAddress

#print axioms Green51PriorityAddress.lowSet
#print axioms Green51PriorityAddress.raised
#print axioms Green51PriorityAddress.raised_peak
#print axioms Green51PriorityAddress.raised_injective
#print axioms Green51PriorityAddress.pack
#print axioms Green51PriorityAddress.pack_read
#print axioms Green51PriorityAddress.pack_injective
#print axioms Green51PriorityAddress.low_count
#print axioms Green51PriorityAddress.row_count
