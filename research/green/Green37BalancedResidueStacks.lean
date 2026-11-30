import Green37CoprimeResidueProducts
import Green37PeriodicKakeyaFibres

/-! # Weighted residue classes give a lower bound for every placement of the progressions -/

open Finset Green37ResidueBoxCompression Green37PeriodicKakeyaFibres Green37PrimeCoordinateUnion
open scoped Classical

namespace Green37BalancedResidueStacks

def stack (L : ℕ) (D : Finset ℕ) (a h : ℕ → ℕ) :=
  D.biUnion fun d => residue L d (a d) ×ˢ range (h d)

def columns (L : ℕ) (f : ℕ → ℕ) := (range L).biUnion fun x => {x} ×ˢ range (f x)

theorem count_columns (L : ℕ) (f : ℕ → ℕ) : (columns L f).card=∑ x∈range L,f x := by
  have dis : ((range L : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun x => {x} ×ˢ range (f x)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hi hj
    exact ne ((mem_singleton.mp (mem_product.mp hi).1).symm.trans (mem_singleton.mp (mem_product.mp hj).1))
  simp only [columns,card_biUnion dis,card_product,card_singleton,card_range,one_mul]

theorem center (L : ℕ) (D : Finset ℕ) (a h : ℕ → ℕ) (period : ∀ d∈D,d ∣ L) :
    (stack L D (fun _ => 0) h).card ≤ (stack L D a h).card := by
  classical
  let e := fun d => if d∈D then d else 1
  have divides (d : ℕ) : e d ∣ L := by
    by_cases hd : d∈D
    · simpa [e,hd] using period d hd
    · simp [e,hd]
  have cmp := extend_right (Green37CoprimeResidueProducts.center L e a divides) (fun d => range (h d)) D
  have fix (t : ℕ → ℕ) : D.biUnion (fun d => residue L (e d) (t d) ×ˢ range (h d))=stack L D t h := by
    apply biUnion_congr rfl
    intro d hd
    simp [e,hd]
  simpa only [fix] using cmp

def height (D : Finset ℕ) (h : ℕ → ℕ) (x : ℕ) := (D.filter fun d => d ∣ x).sup h

theorem centered_size (L : ℕ) (D : Finset ℕ) (h : ℕ → ℕ) :
    (stack L D (fun _ => 0) h).card=∑ x∈range L,height D h x := by
  have eq : stack L D (fun _ => 0) h=columns L (height D h) := by
    ext v
    constructor
    · intro hv
      obtain ⟨d,hd,w⟩ := mem_biUnion.mp hv
      obtain ⟨pos,ht⟩ := mem_product.mp w
      obtain ⟨small,cong⟩ := mem_filter.mp pos
      have bound : v.2 < height D h v.1 := Finset.lt_sup_iff.mpr
        ⟨d,mem_filter.mpr ⟨hd,Nat.modEq_zero_iff_dvd.mp cong⟩,mem_range.mp ht⟩
      exact mem_biUnion.mpr ⟨v.1,small,mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr bound⟩⟩
    · intro hv
      obtain ⟨x,hx,w⟩ := mem_biUnion.mp hv
      obtain ⟨first,level⟩ := mem_product.mp w
      have eq := mem_singleton.mp first
      obtain ⟨d,hd,ht⟩ := Finset.lt_sup_iff.mp (mem_range.mp level : v.2 < height D h x)
      obtain ⟨inside,dv⟩ := mem_filter.mp hd
      exact mem_biUnion.mpr ⟨d,inside,mem_product.mpr
        ⟨mem_filter.mpr ⟨eq ▸ hx,Nat.modEq_zero_iff_dvd.mpr (eq ▸ dv)⟩,mem_range.mpr ht⟩⟩
  rw [eq,count_columns]

theorem floor_lower (A D : Finset ℕ) (L k : ℕ) (lp : 0 < L) (a : ℕ → ℕ)
    (period : ∀ d∈D,d ∣ L) (covers : ∀ d∈D,line (a d) d k ⊆ A) :
    (∑ x∈range L,height D (fun d => k/(L/d)) x) ≤ A.card := by
  let h := fun d => k/(L/d)
  let f := fun x => (fibre A L x).card
  have sub : stack L D a h ⊆ columns L f := by
    intro v hv
    obtain ⟨d,hd,w⟩ := mem_biUnion.mp hv
    obtain ⟨p,level⟩ := mem_product.mp w
    obtain ⟨sx,compat⟩ := mem_filter.mp p
    have dp := Nat.pos_of_dvd_of_pos (period d hd) lp
    obtain ⟨n,eq⟩ := period d hd
    have np : 0 < n := by
      by_contra! zero
      have nz : n = 0 := by omega
      simp [nz] at eq
      omega
    have sm : v.1 < d*n := eq ▸ mem_range.mp sx
    have lo := lower d n (a d) v.1 k dp np sm compat.symm
    have inside : fibre (line (a d) d k) L v.1 ⊆ fibre A L v.1 := filter_subset_filter _ (covers d hd)
    have exact_height : h d=k/n := by simp [h,eq,dp]
    have enough : v.2 < f v.1 := (mem_range.mp level).trans_le
      ((exact_height.symm ▸ (eq.symm ▸ lo)).trans (card_le_card inside))
    exact mem_biUnion.mpr ⟨v.1,sx,mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr enough⟩⟩
  have cap : (columns L f).card=A.card := by
    rw [count_columns]
    symm
    exact card_eq_sum_card_fiberwise (f:=fun y => y%L) (fun _ _ => mem_range.mpr (Nat.mod_lt _ lp))
  rw [←centered_size]
  exact (center L D a h period).trans ((card_le_card sub).trans_eq cap)

#print axioms count_columns
#print axioms center
#print axioms centered_size
#print axioms floor_lower

end Green37BalancedResidueStacks
