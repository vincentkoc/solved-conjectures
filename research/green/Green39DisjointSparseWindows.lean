import Green39HeavyOffsetShadow

/-! # A sparse centre window misses an output block -/

open Finset Green39LightOffsetIncidence Green39HeavyOffsetShadow
open scoped Classical

namespace Green39DisjointSparseWindows

def inputs (m w a : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun t => m-1 ≤ a+t ∧ a+t < m-1+w

def outputs (m w a : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (inputs m w a T).image fun t => a+t

theorem sparse_row {m w a r : ℕ} (wp : 0 < w) (ha : a ∈ range (m+w-1)) (T : Finset ℕ)
    (free : a ∉ (heavy (range (m/w+2)) (bin w) T r w).biUnion (region m w)) :
    r*(outputs m w a T).card < w := by
  let D := range (m/w+2)
  let V := inputs m w a T
  let i := (m-1-a)/w
  let H := heavy D (bin w) T r w
  have light (j) (hj : j ∈ D) : 2*r*(V ∩ bin w j).card < w := by
    by_cases mem : j ∈ H
    · have none : V ∩ bin w j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨access,bt⟩ := mem_inter.mp ht
        have e := (mem_filter.mp access).2
        exact free (mem_biUnion.mpr ⟨j,mem,mem_filter.mpr ⟨ha,t,bt,e⟩⟩)
      simp [none,wp]
    · have original : 2*r*(T ∩ bin w j).card < w :=
        lt_of_not_ge fun le => mem (mem_filter.mpr ⟨hj,le⟩)
      have sub : V ∩ bin w j ⊆ T ∩ bin w j := inter_subset_inter_right (filter_subset ..)
      exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt original
  have fits : V ⊆ (V ∩ bin w i) ∪ (V ∩ bin w (i+1)) := by
    intro t ht
    obtain ⟨_,lo,hi⟩ := mem_filter.mp ht
    rcases accessible wp lo hi with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨ht,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨ht,h⟩)
  have ij := indices (m:=m) (a:=a) wp
  have cmp := Nat.mul_le_mul_left r ((card_le_card fits).trans (card_union_le ..))
  rw [Nat.mul_add] at cmp
  have li := light i ij.1
  have lj := light (i+1) ij.2
  rw [Nat.mul_assoc] at li lj
  exact (Nat.mul_le_mul_left r (show (outputs m w a T).card ≤ V.card from card_image_le)).trans_lt (by omega)

theorem missed {m w r : ℕ} (wp : 0 < w) (rp : 0 < r) (A T : Finset ℕ)
    (inside : A ⊆ range (m+w-1)) (few : A.card ≤ r)
    (free : Disjoint A ((heavy (range (m/w+2)) (bin w) T r w).biUnion (region m w))) :
    ∃ y ∈ Ico (m-1) (m-1+w), ∀ a∈A, ∀ t∈T, a+t ≠ y := by
  let Y := Ico (m-1) (m-1+w)
  have len : Y.card = w := by simp [Y]
  have cover := uncovered A Y (fun a => outputs m w a T) rp (len ▸ wp) few (by
    intro a ha
    rw [len]
    exact sparse_row wp (inside ha) T (fun h => disjoint_left.mp free ha h))
  obtain ⟨y,hy,absent⟩ := not_subset.mp cover
  refine ⟨y,hy,?_⟩
  intro a ha t ht eq
  apply absent
  have mem : t ∈ inputs m w a T := mem_filter.mpr ⟨ht,eq ▸ mem_Ico.mp hy⟩
  exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨t,mem,eq⟩⟩

#print axioms sparse_row
#print axioms missed

end Green39DisjointSparseWindows
