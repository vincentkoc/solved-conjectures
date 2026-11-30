import Green86LacunaryGridMoment
import Green86DilationSlidingCells

/-! Identify the integer grid blocks with the cells of the actual circle dilation. -/

namespace Green86DilationGridCoordinates

open Finset Green86FrequencyCellCounts Green86LacunaryGridBlocks Green86OccupancyBlocks
  Green86LacunaryGridMoment Green86DilationSlidingCells

noncomputable def parameter (A : Finset ℕ) (x : ℕ) : ℝ := (x:ℝ)/(A.card*common A)

theorem width_pos {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (i : ℕ) :
    0 < width A i := prod_pos fun j hj => hp j (mem_erase.mp hj).2

theorem quotient {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (x i : ℕ) (hi : i∈A) :
    cell A.card (parameter A x*i) = (x/width A i:ℕ) := by
  have hn : 0 < A.card := card_pos.mpr ⟨i,hi⟩
  have hc := common_pos hp
  have hw := width_pos hp i
  have id : (i:ℝ)*(width A i:ℝ)=common A := by exact_mod_cast den hi
  have same : (A.card:ℝ)*(parameter A x*i)=(x:ℝ)/width A i := by
    unfold parameter
    field_simp
    linear_combination (x:ℝ)*id
  rw [cell,same,Int.floor_div_natCast,Int.floor_natCast]
  rfl

theorem block_hit {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) {x : ℕ} (hx : x∈grid A)
    (i : ℕ) (hi : i∈A) :
    hit (family A ((x/width A i)%A.card) i) x := by
  let n := A.card
  let v := width A i
  have hn : 0 < n := card_pos.mpr ⟨i,hi⟩
  have hv : 0 < v := width_pos hp i
  have hnM : x < (i*n)*v := by
    have h := mem_range.mp hx
    change x < n*common A at h
    rw [←den hi] at h
    change x < i*n*width A i
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  let q := x/v/n
  have hq : q < i := (Nat.div_lt_iff_lt_mul hn).mpr
    ((Nat.div_lt_iff_lt_mul hv).mpr hnM)
  let j := (x/v)%n
  have s : start n j v q=(x/v)*v := by
    unfold start
    rw [show n*q+j=x/v from Nat.div_add_mod (x/v) n]
  refine ⟨interval (start n j v q) v,mem_image_of_mem _ (mem_range.mpr hq),?_⟩
  apply mem_Ico.mpr
  rw [s]
  constructor
  · exact Nat.div_mul_le_self _ _
  · have h := Nat.mod_lt x hv
    have e := Nat.mod_add_div x v
    nlinarith only [h,e]

end Green86DilationGridCoordinates

#print axioms Green86DilationGridCoordinates.parameter
#print axioms Green86DilationGridCoordinates.width_pos
#print axioms Green86DilationGridCoordinates.quotient
#print axioms Green86DilationGridCoordinates.block_hit
