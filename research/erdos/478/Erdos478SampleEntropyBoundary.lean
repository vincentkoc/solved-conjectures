import Erdos478SamplePhaseInformation

/-! # Uniform control of the two boundary terms in a shifted interval -/
namespace Erdos478.WeightedInformation
open Finset Real SampleEntropy
noncomputable section
variable {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

theorem conditionalEntropy_nonneg (I : Finset X) (s : X → Z) (f : X → Y) :
    0≤conditionalEntropy I s f := div_nonneg (conditionalTotal_nonneg ..) (Nat.cast_nonneg _)

theorem conditionalEntropy_le_card (I : Finset X) (s : X → Z) (f : X → Y) :
    conditionalEntropy I s f≤I.card := by
  by_cases hI : I.Nonempty
  · have pos : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hI
    rw [conditionalEntropy,div_le_iff₀ pos,conditional_sum]
    calc
      _ ≤ ∑ _x∈I,(I.card:ℝ) := by
        refine sum_le_sum fun x hx => ?_
        let J := part I s (s x)
        have hj : x∈J := mem_filter.mpr ⟨hx,rfl⟩
        have fr : (1:ℝ)≤freq J f (f x) := by exact_mod_cast pos_freq (mem_image_of_mem f hj)
        have hjI : (J.card:ℝ)≤I.card := by exact_mod_cast card_filter_le ..
        have rat : (J.card:ℝ)/freq J f (f x)≤J.card :=
          div_le_self (Nat.cast_nonneg _) fr
        have ok : (0:ℝ)<J.card := by exact_mod_cast card_pos.mpr ⟨x,hj⟩
        exact (log_le_sub_one_of_pos (div_pos ok (by linarith : (0:ℝ)<freq J f (f x)))).trans
          (by linarith only [rat,hjI])
      _ = _ := by simp [nsmul_eq_mul]
  · rw [not_nonempty_iff_eq_empty.mp hI]
    simp [conditionalEntropy]

/-- Extending a sample by two points costs at most four units per observable in the entropy bound. -/
theorem remove_boundary_factor {N H e t : ℝ} (pos : 0<N) (two : H=N+2) (large : 4≤H)
    (cap : e≤H) (bound : t*N≤H*e) : t≤e+4 := by
  have cost : 2*e≤4*N := by linarith
  rw [two] at bound
  have b : t*N≤(e+4)*N := by linarith only [cost,bound]
  exact ((mul_le_mul_iff_left₀ pos).mp b)

#print axioms conditionalEntropy_le_card
#print axioms remove_boundary_factor
end
end Erdos478.WeightedInformation
