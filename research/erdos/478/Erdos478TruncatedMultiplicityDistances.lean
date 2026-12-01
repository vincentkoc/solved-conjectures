import Erdos478SampledMultiplicityCoefficients

/-! Exact count and moment of a finite occupancy histogram. Bounding its
tail turns simultaneous estimation of low multiplicities into an ℓ¹ guarantee. -/
namespace Erdos478.MultiplicitySamples
open Finset
open scoped Classical
variable {α β : Type*} [DecidableEq β]

theorem group_cells (V : Finset α) (Y : Finset β) (f : α → β) (U : Finset ℕ) (w : ℕ → ℝ) :
    (∑ j∈U,w j*(multiplicity V Y f j:ℝ))=
    ∑ y∈Y,if (V.filter (fun i ↦ f i=y)).card∈U then w (V.filter (fun i ↦ f i=y)).card else 0 := by
  let b (y : β) := (V.filter (fun i ↦ f i=y)).card
  have count (j : ℕ) : w j*(multiplicity V Y f j:ℝ)=∑ y∈Y,(if b y=j then w j else 0) := by
    simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  rw [sum_congr rfl (fun j _ ↦ count j),sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [b,Finset.sum_ite_eq]

theorem right_tail (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y)
    (R : ℕ) (U : Finset ℕ) (upper : ∀ j∈U,R<j) :
    ((R:ℝ)+1)*(∑ j∈U,(multiplicity V Y f j:ℝ))≤V.card := by
  let b (y : β) := (V.filter (fun i ↦ f i=y)).card
  have total : (∑ y∈Y,(b y:ℝ))=V.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=V) (t:=Y) (f:=f) (fun i hi ↦ covers (mem_image_of_mem _ hi))).symm
  rw [mul_sum,group_cells V Y f U (fun _ ↦ (R:ℝ)+1),←total]
  apply sum_le_sum
  intro y _
  split_ifs with hi
  · exact_mod_cast (upper _ hi)
  · exact Nat.cast_nonneg _

noncomputable def histogramLoss (V : Finset α) (Y : Finset β) (f : α → β) (R : ℕ) (a : ℕ → ℝ) :=
  ∑ j∈range (max V.card R+1),|(if j≤R then a j else 0)-(multiplicity V Y f j:ℝ)|

theorem histogram_budget (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y)
    (R : ℕ) (a : ℕ → ℝ) (B : ℝ) (good : ∀ j≤R,|a j-(multiplicity V Y f j:ℝ)|≤B) :
    histogramLoss V Y f R a≤((R:ℝ)+1)*B+V.card/((R:ℝ)+1) := by
  let U := range (R+1)
  let T := range (max V.card R+1)
  have sub : U⊆T := range_mono (Nat.succ_le_succ (le_max_right _ _))
  have tail := right_tail V Y f covers R (T\U) (fun j hj ↦ by
    have h := (mem_sdiff.mp hj).2
    change j∉range (R+1) at h
    simp only [mem_range,not_lt] at h
    omega)
  have rp : 0<(R:ℝ)+1 := by positivity
  rw [mul_comm] at tail
  have high := (le_div_iff₀ rp).mpr tail
  unfold histogramLoss
  change ∑ j∈T,_≤_
  rw [←sum_sdiff sub]
  have low : (∑ j∈U,|(if j≤R then a j else 0)-(multiplicity V Y f j:ℝ)|)≤((R:ℝ)+1)*B := by
    calc
      _ ≤ ∑ _j∈U,B := sum_le_sum fun j hj ↦ by
        have h : j≤R := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simpa only [if_pos h] using good j h
      _ = _ := by simp [U]
  have hi : (∑ j∈T\U,|(if j≤R then a j else 0)-(multiplicity V Y f j:ℝ)|)=∑ j∈T\U,(multiplicity V Y f j:ℝ) := by
    apply sum_congr rfl
    intro j hj
    have h : ¬j≤R := fun h ↦ (mem_sdiff.mp hj).2 (mem_range.mpr (by omega))
    simp [h]
  rw [hi]
  linarith

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.group_cells
#print axioms Erdos478.MultiplicitySamples.right_tail
#print axioms Erdos478.MultiplicitySamples.histogramLoss
#print axioms Erdos478.MultiplicitySamples.histogram_budget
