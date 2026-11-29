import Erdos478FrequencyBinCapacity

/-! # Entropy cost of specifying a finite partition cell -/
namespace Erdos478.SampleEntropy
open Finset
noncomputable section
variable {X Y : Type*} [DecidableEq Y]

theorem reciprocal_fibre_sum (I : Finset X) (f : X → Y) :
    ∑ i ∈ I,1/(freq I f (f i):ℝ)=((I.image f).card:ℝ) := by
  have maps : ∀ i∈I,f i∈I.image f := fun i hi => mem_image_of_mem _ hi
  rw [←sum_fiberwise_of_maps_to maps]
  calc _ = ∑ _y ∈ I.image f,(1:ℝ) := sum_congr rfl fun y hy => by
         have nz : (freq I f y:ℝ)≠0 := by exact_mod_cast (pos_freq hy).ne'
         calc _ = ∑ _i ∈ I.filter (fun i => f i=y),1/(freq I f y:ℝ) :=
                sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
              _ = 1 := by rw [sum_const,nsmul_eq_mul];change (freq I f y:ℝ)*(1/freq I f y)=1;field_simp
       _ = _ := by simp

/-- On average the log size of the occupied cell loses at most the log of the number of cells. -/
theorem log_cell_size (I : Finset X) (f : X → Y) (hI : I.Nonempty) {M : ℕ}
    (capacity : (I.image f).card≤M) :
    (I.card:ℝ)*(Real.log I.card-Real.log M)≤∑ i ∈ I,Real.log (freq I f (f i)) := by
  have hN : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hI
  have hM : (0:ℝ)<M := by exact_mod_cast (card_pos.mpr (hI.image f)).trans_le capacity
  have each (i : X) (hi : i∈I) :
      Real.log I.card-Real.log M-Real.log (freq I f (f i))≤
        ((I.card:ℝ)/M)*(1/(freq I f (f i):ℝ))-1 := by
    have h : (0:ℝ)<freq I f (f i) := by exact_mod_cast pos_freq (mem_image_of_mem f hi)
    rw [←Real.log_div hN.ne' hM.ne',←Real.log_div (div_pos hN hM).ne' h.ne',←div_eq_mul_one_div]
    exact Real.log_le_sub_one_of_pos (div_pos (div_pos hN hM) h)
  have sum := sum_le_sum each
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,reciprocal_fibre_sum,mul_one] at sum
  have scale : ((I.card:ℝ)/M)*(I.image f).card≤I.card := by
    calc _ ≤ ((I.card:ℝ)/M)*M := mul_le_mul_of_nonneg_left (by exact_mod_cast capacity) (by positivity)
         _ = _ := div_mul_cancel₀ _ hM.ne'
  linarith

#print axioms reciprocal_fibre_sum
#print axioms log_cell_size
end
end Erdos478.SampleEntropy
