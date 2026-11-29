import Erdos478WeightedAnchorBudget

/-! # Charging distinct small-span collisions to a single prime score -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section
variable {ℓ v : ℕ}

theorem charge_distinct {ι : Type*} (D : Finset ι) (f : ι → Label ℓ v × Label ℓ v)
    {p Q H h : ℕ} (prime : p.Prime) (inject : Set.InjOn f D)
    (fits : ∀ i∈D,f i∈pairs ℓ v Q H) (div : ∀ i∈D,p∣((f i).1.det (f i).2).natAbs)
    (span : ∀ i∈D,radius (f i)≤h) :
    (D.card:ℝ)≤(h:ℝ)^2*weightedScore ℓ v p Q H := by
  let T := D.image f
  have sub : T⊆pairs ℓ v Q H := by
    intro z mz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mz
    exact fits i hi
  have one (z) (mz : z∈T) : (1:ℝ)≤(h:ℝ)^2*pairWeight p z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mz
    have m := fits i hi
    have nz := (mem_pairs.mp m).2.2
    have val : 1≤((f i).1.det (f i).2).natAbs.factorization p :=
      (prime.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr nz).ne').mp (by simpa using div i hi)
    have vr : (1:ℝ)≤((f i).1.det (f i).2).natAbs.factorization p := by exact_mod_cast val
    have rad : (0:ℝ)<radius (f i) := by exact_mod_cast (radius_bounds m).1
    have hrad : (radius (f i):ℝ)≤h := by exact_mod_cast span i hi
    unfold pairWeight
    rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos rad),one_mul]
    exact (pow_le_pow_left₀ rad.le hrad 2).trans (le_mul_of_one_le_right (sq_nonneg _) vr)
  have tc : T.card=D.card := card_image_of_injOn inject
  calc (D.card:ℝ)=∑ _z∈T,(1:ℝ) := by simp [tc]
       _≤∑ z∈T,(h:ℝ)^2*pairWeight p z := sum_le_sum one
       _≤_ := by
         rw [←mul_sum]
         exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => pairWeight_nonneg p z)) (sq_nonneg _)

#print axioms charge_distinct
end
end Erdos478.AnchorQuotients
