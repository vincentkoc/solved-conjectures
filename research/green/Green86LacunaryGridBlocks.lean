import Green86FrequencyCellCounts
import Green86OccupancyBlocks

/-! The cost of all copies of one frequency cell adjacent to a given
grid interval is controlled by the ratio between the two widths. -/

namespace Green86LacunaryGridBlocks

open Finset Green86FrequencyCellCounts Green86OccupancyBlocks

def interval (lo u : ℕ) : Finset ℕ := Ico lo (lo+u)

def copies (n j v b : ℕ) : Finset (Finset ℕ) :=
  (range b).image fun q => interval (start n j v q) v

theorem length (lo u : ℕ) : (interval lo u).card=u := by simp [interval]

theorem adjacent_size (n j v b lo u : ℕ) :
    ∑ Q ∈ adjacent (interval lo u) (copies n j v b), Q.card ≤
      (children n j v b lo u).card*v := by
  classical
  let C := adjacent (interval lo u) (copies n j v b)
  have cardQ (Q : Finset ℕ) (h : Q∈C) : Q.card=v := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
    exact length _ _
  have inc : C ⊆ (children n j v b lo u).image (fun q => interval (start n j v q) v) := by
    intro Q h
    obtain ⟨inside,x,hx⟩ := mem_filter.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp inside
    obtain ⟨px,cx⟩ := mem_inter.mp hx
    exact mem_image_of_mem _ (contains (mem_range.mp hq) (mem_Ico.mp px).1
      (mem_Ico.mp px).2 (mem_Ico.mp cx).1 (mem_Ico.mp cx).2)
  have le := (card_le_card inc).trans card_image_le
  calc
    ∑ Q ∈ C, Q.card = ∑ _ ∈ C, v := sum_congr rfl cardQ
    _ = _ := sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right v le

theorem adjacent_bound {n : ℕ} (hn : 0 < n) (j v b lo u : ℕ) :
    (∑ Q ∈ adjacent (interval lo u) (copies n j v b), (Q.card:ℝ)) ≤ (u:ℝ)/n+2*v := by
  have h := (Nat.mul_le_mul_right n (adjacent_size n j v b lo u)).trans
    (show (children n j v b lo u).card*v*n ≤ u+2*(n*v) by
      simpa only [mul_assoc,mul_comm v n] using count hn j v b lo u)
  have hr : (∑ Q ∈ adjacent (interval lo u) (copies n j v b), (Q.card:ℝ))*(n:ℝ) ≤
      (u:ℝ)+2*(n:ℝ)*v := by exact_mod_cast (by nlinarith only [h] :
        (∑ Q ∈ adjacent (interval lo u) (copies n j v b), Q.card)*n ≤ u+2*n*v)
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  calc
    _ ≤ ((u:ℝ)+2*(n:ℝ)*v)/n := (le_div_iff₀ pos).mpr hr
    _ = _ := by field_simp

theorem whole_size (n j v b : ℕ) (P : Finset ℕ) :
    ∑ Q ∈ adjacent P (copies n j v b), Q.card ≤ b*v := by
  let C := adjacent P (copies n j v b)
  have sz (Q : Finset ℕ) (h : Q∈C) : Q.card=v := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
    exact length _ _
  have many : C.card ≤ b := (card_filter_le ..).trans
    (card_image_le.trans_eq (card_range b))
  calc
    ∑ Q ∈ C, Q.card = ∑ _ ∈ C, v := sum_congr rfl sz
    _ = _ := sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right v many

end Green86LacunaryGridBlocks

#print axioms Green86LacunaryGridBlocks.interval
#print axioms Green86LacunaryGridBlocks.copies
#print axioms Green86LacunaryGridBlocks.length
#print axioms Green86LacunaryGridBlocks.adjacent_size
#print axioms Green86LacunaryGridBlocks.adjacent_bound
#print axioms Green86LacunaryGridBlocks.whole_size
