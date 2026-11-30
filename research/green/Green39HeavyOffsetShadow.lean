import Green39LightOffsetIncidence

/-! # Two-bin incidence and the size of a forbidden centre shadow -/

open Finset Green39LightOffsetIncidence
open scoped Classical

namespace Green39HeavyOffsetShadow

def bin (w j : ℕ) := Ico (j*w) ((j+1)*w)

def region (m w j : ℕ) : Finset ℕ :=
  (range (m+w-1)).filter fun a => ∃ t ∈ bin w j, m-1 ≤ a+t ∧ a+t < m-1+w

theorem bins_disjoint (w : ℕ) (D : Finset ℕ) : (D : Set ℕ).PairwiseDisjoint (bin w) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨lo,up⟩ := mem_Ico.mp hx
  obtain ⟨lo',up'⟩ := mem_Ico.mp hy
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (not_lt_of_ge (lo'.trans' (Nat.mul_le_mul_right w (Nat.succ_le_of_lt lt)))) up
  · exact (not_lt_of_ge (lo.trans' (Nat.mul_le_mul_right w (Nat.succ_le_of_lt gt)))) up'

theorem two_bins {w u t : ℕ} (wp : 0 < w) (lo : u ≤ t) (hi : t < u+w) :
    t ∈ bin w (u/w) ∨ t ∈ bin w (u/w+1) := by
  have low := Nat.div_mul_le_self u w
  have rem := Nat.mod_lt u wp
  have eq := Nat.div_add_mod u w
  rw [Nat.mul_comm w] at eq
  by_cases first : t < (u/w+1)*w
  · exact Or.inl (mem_Ico.mpr ⟨low.trans lo,first⟩)
  · refine Or.inr (mem_Ico.mpr ⟨by omega,?_⟩)
    simp only [Nat.add_mul,one_mul]
    omega

theorem accessible {m w a t : ℕ} (wp : 0 < w) (left : m-1 ≤ a+t) (right : a+t < m-1+w) :
    t ∈ bin w ((m-1-a)/w) ∨ t ∈ bin w ((m-1-a)/w+1) :=
  two_bins wp (by omega) (by omega)

theorem indices {m w a : ℕ} (wp : 0 < w) :
    (m-1-a)/w ∈ range (m/w+2) ∧ (m-1-a)/w+1 ∈ range (m/w+2) := by
  have h : (m-1-a)/w ≤ m/w := Nat.div_le_div_right (show m-1-a ≤ m by omega)
  simp only [mem_range]
  omega

theorem shadow_size (m w j : ℕ) :
    (region m w j).card ≤ 2*w := by
  let lo := m-1-(j*w+w-1)
  let hi := m-1+w-j*w
  have inner : region m w j ⊆ Ico lo hi := by
    intro a ha
    obtain ⟨_,t,bt,left,right⟩ := mem_filter.mp ha
    obtain ⟨tl,th⟩ := mem_Ico.mp bt
    rw [Nat.add_mul,one_mul] at th
    exact mem_Ico.mpr ⟨by dsimp [lo];omega,by dsimp [hi];omega⟩
  have h := card_le_card inner
  rw [Nat.card_Ico] at h
  dsimp [lo,hi] at h
  omega

theorem total_shadow (m w : ℕ) (H : Finset ℕ) :
    (H.biUnion (region m w)).card ≤ H.card*(2*w) := by
  simpa using (card_biUnion_le.trans (sum_le_sum (fun j (_ : j ∈ H) => shadow_size m w j)))

#print axioms bins_disjoint
#print axioms two_bins
#print axioms accessible
#print axioms indices
#print axioms shadow_size
#print axioms total_shadow

end Green39HeavyOffsetShadow
