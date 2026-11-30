import Green86LacunaryGridBlocks
import Green86OccupancyMoment

/-! Use a common denominator so that each frequency partitions the
parameter interval into exact integer blocks of its own width. -/

namespace Green86LacunaryGridMoment

open Finset Green86LacunaryGridBlocks Green86OccupancyBlocks Green86OccupancyProduct
  Green86OccupancyMoment

def common (A : Finset ℕ) : ℕ := ∏ i ∈ A, i
def width (A : Finset ℕ) (i : ℕ) : ℕ := ∏ j ∈ A.erase i, j
def grid (A : Finset ℕ) : Finset ℕ := range (A.card*common A)
def family (A : Finset ℕ) (j i : ℕ) : Finset (Finset ℕ) :=
  copies A.card j (width A i) i

theorem den {A : Finset ℕ} {i : ℕ} (hi : i∈A) : i*width A i=common A := by
  exact mul_prod_erase A id hi

theorem common_pos {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) : 0 < common A :=
  prod_pos hp

theorem root {A : Finset ℕ} (j : ℕ) :
    cost (family A j) A (grid A) ≤ (grid A).card := by
  unfold cost
  calc
    _ ≤ ∑ _ ∈ A, (common A:ℝ) := by
      apply sum_le_sum
      intro i hi
      have h := (whole_size A.card j (width A i) i (grid A)).trans_eq (den hi)
      exact_mod_cast h
    _ = _ := by simp [grid]

theorem child {A : Finset ℕ} {D : ℝ} (hp : ∀ i∈A, 0 < i)
    (rows : ∀ i∈A, ∑ l ∈ later A i, (i:ℝ)/l ≤ D)
    (j i : ℕ) (hi : i∈A) (Q : Finset ℕ) (hQ : Q∈family A j i) :
    cost (family A j) (later A i) Q ≤ (1+2*D)*Q.card := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp hQ
  let u : ℝ := width A i
  have hn : 0 < A.card := card_pos.mpr ⟨i,hi⟩
  have hn' : (0:ℝ) < A.card := by exact_mod_cast hn
  have term (l : ℕ) (hl : l∈later A i) :
      (width A l : ℝ)=u*((i:ℝ)/l) := by
    have hla := (mem_filter.mp hl).1
    have lpos : (0:ℝ) < l := by exact_mod_cast hp l hla
    rw [←mul_div_assoc,eq_div_iff lpos.ne']
    dsimp [u]
    exact_mod_cast (show width A l*l=width A i*i by
      simpa only [mul_comm] using (den hla).trans (den hi).symm)
  rw [length]
  unfold cost
  have hx : ((later A i).card:ℝ) ≤ A.card := by exact_mod_cast card_le_card (filter_subset _ A)
  calc
    _ ≤ ∑ l ∈ later A i, (u/A.card+2*(u*((i:ℝ)/l))) := by
      apply sum_le_sum
      intro l hl
      have h := adjacent_bound hn j (width A l) l (Green86FrequencyCellCounts.start A.card j
        (width A i) q) (width A i)
      exact h.trans_eq (by rw [term l hl])
    _ = (later A i).card*(u/A.card)+(2*u)*(∑ l ∈ later A i, (i:ℝ)/l) := by
      rw [sum_add_distrib,mul_sum]
      simp only [sum_const,nsmul_eq_mul]
      congr 1
      apply sum_congr rfl
      intro l _
      ring
    _ ≤ (A.card:ℝ)*(u/A.card)+(2*u)*D := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hx (by dsimp [u]; positivity)
      · exact mul_le_mul_of_nonneg_left (rows i hi) (by dsimp [u]; positivity)
    _ = _ := by dsimp [u]; field_simp

end Green86LacunaryGridMoment

#print axioms Green86LacunaryGridMoment.common
#print axioms Green86LacunaryGridMoment.width
#print axioms Green86LacunaryGridMoment.grid
#print axioms Green86LacunaryGridMoment.family
#print axioms Green86LacunaryGridMoment.den
#print axioms Green86LacunaryGridMoment.common_pos
#print axioms Green86LacunaryGridMoment.root
#print axioms Green86LacunaryGridMoment.child
