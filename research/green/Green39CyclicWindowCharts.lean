import Green39DisjointSparseWindows
import Green39DirectedGapMarks

/-! # Nonwrapping charts for consecutive source windows in a cyclic group -/

open Finset
open scoped Classical Pointwise

namespace Green39CyclicWindowCharts

def address (p z a : ℕ) : ZMod p := ((z+a : ℕ):ZMod p)

def window (p z l : ℕ) : Finset (ZMod p) := (range l).image (address p z)

def sample {p : ℕ} (z l : ℕ) (A : Finset (ZMod p)) : Finset ℕ :=
  (range l).filter fun a => address p z a ∈ A

theorem inj {p z l : ℕ} [NeZero p] (room : z+l ≤ p) :
    Set.InjOn (address p z) (range l) := by
  intro x hx y hy eq
  have xl := mem_range.mp hx
  have yl := mem_range.mp hy
  have cmp := congrArg ZMod.val eq
  simp only [address,ZMod.val_natCast_of_lt (by omega : z+x < p),
    ZMod.val_natCast_of_lt (by omega : z+y < p)] at cmp
  omega

theorem size {p z l : ℕ} [NeZero p] (room : z+l ≤ p) : (window p z l).card=l := by
  rw [window,card_image_of_injOn (inj room),card_range]

theorem image_sample {p : ℕ} (z l : ℕ) (A : Finset (ZMod p)) :
    (sample z l A).image (address p z) = A ∩ window p z l := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨inside,member⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨member,mem_image.mpr ⟨a,inside,rfl⟩⟩
  · intro hx
    obtain ⟨xa,xw⟩ := mem_inter.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp xw
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,xa⟩,rfl⟩

theorem sample_size {p z l : ℕ} [NeZero p] (room : z+l ≤ p) (A : Finset (ZMod p)) :
    (sample z l A).card=(A ∩ window p z l).card := by
  rw [←image_sample,card_image_of_injOn]
  exact (inj room).mono (filter_subset ..)

theorem align {p l : ℕ} (i : Fin (p/l)) : i.val*l+l ≤ p := by
  have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt i.isLt)
  simpa only [Nat.succ_mul] using h.trans (Nat.div_mul_le_self ..)

theorem disjoint {p l : ℕ} [NeZero p] {i j : Fin (p/l)} (ne : i ≠ j) :
    Disjoint (window p (i.val*l) l) (window p (j.val*l) l) := by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,eq⟩ := mem_image.mp hj
  have a' := mem_range.mp ha
  have b' := mem_range.mp hb
  have ai := align i
  have aj := align j
  have e := congrArg ZMod.val eq
  simp only [address,ZMod.val_natCast_of_lt (by omega : i.val*l+a < p),
    ZMod.val_natCast_of_lt (by omega : j.val*l+b < p)] at e
  have same : i.val=j.val := by
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h
      omega
    · exact eq
    · have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at h
      omega
  exact ne (Fin.ext same)

theorem rectify {p m w z y : ℕ} [NeZero p] {A : Finset (ZMod p)} {T : Finset ℕ}
    (offsets : T ⊆ range m) (cover : A + T.image (Nat.cast : ℕ → ZMod p) = univ)
    (hy : y ∈ Ico (m-1) (m-1+w)) :
    ∃ a ∈ sample z (m+w-1) A, ∃ t ∈ T, a+t=y := by
  have present : address p z y ∈ A+T.image (Nat.cast : ℕ → ZMod p) := cover ▸ mem_univ _
  obtain ⟨a,ha,_,hb,eq⟩ := mem_add.mp present
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  have inT := mem_range.mp (offsets ht)
  obtain ⟨left,right⟩ := mem_Ico.mp hy
  have ty : t ≤ y := by omega
  have id : address p z (y-t)=a := by
    dsimp [address] at eq ⊢
    push_cast [Nat.cast_sub ty]
    push_cast at eq
    linear_combination -eq
  exact ⟨y-t,mem_filter.mpr ⟨mem_range.mpr (by omega),id ▸ ha⟩,t,ht,by omega⟩

#print axioms inj
#print axioms size
#print axioms image_sample
#print axioms sample_size
#print axioms align
#print axioms disjoint
#print axioms rectify

end Green39CyclicWindowCharts
