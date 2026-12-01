import Green51CompressedScalarMean
import Green51CubicShearCompressionRank
import Green51CubicTraceKernel

/-! # the neutral fibre supplies the reciprocal image size -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ReducedTrace Green51ReciprocalCubes Green51CompressedCubicRows Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem neutral_kernel (A : K →ₗ[F] K) : labelMean 0 0 A 0 0 =
    ((univ.filter (fun h => A h=0)).card:ℝ)/(Fintype.card K:ℝ) := by
  rw [neutral_label]
  unfold cellSum
  simp [tower,additive,sign_zero]

theorem neutral_probability (A : K →ₗ[F] K) :
    labelMean 0 0 A 0 0 = 1/(2:ℝ)^Module.finrank F A.range := by
  classical
  have zero : (univ.filter (fun h => A h=0)).card=2^(Module.finrank F A.ker) := Green51CubicOmissions.zero_count A
  rw [neutral_kernel,zero,Module.card_eq_pow_finrank (K := F),ZMod.card,
    ←A.finrank_range_add_finrank_ker,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

theorem compressed_distance (A : K →ₗ[F] K) {ε : ℝ} (pos : 0 ≤ ε)
    (scale : ((labelSet A).card:ℝ)^8*(4+2*(zeroCost 1:ℝ))^2 ≤ ε^8*(Fintype.card K:ℝ)) :
    |compressedMean 0 0 A 0-1/(2:ℝ)^Module.finrank F A.range| ≤ ε := by
  classical
  let S := labelSet A
  have count : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨0,label_nonempty A⟩
  have each (y : K) (mem : y∈S.erase 0) : |labelMean 0 0 A 0 y| ≤ ε/(S.card:ℝ) :=
    active_label_small 0 0 A 0 y (Or.inl (mem_erase.mp mem).1) pos scale
  have sum := sum_erase_add (s := S) (a := 0) (fun y => labelMean 0 0 A 0 y) (label_nonempty A)
  rw [sum_labels,←neutral_probability]
  change |(∑ y∈S,labelMean 0 0 A 0 y)-labelMean 0 0 A 0 0| ≤ ε
  rw [←sum,add_sub_cancel_right]
  calc _ ≤ ∑ y∈S.erase 0,|labelMean 0 0 A 0 y| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _y∈S.erase 0,ε/(S.card:ℝ) := sum_le_sum each
       _ = ((S.erase 0).card:ℝ)*(ε/(S.card:ℝ)) := by simp only [sum_const,nsmul_eq_mul]
       _ ≤ (S.card:ℝ)*(ε/(S.card:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset (0:K) S)) (div_nonneg pos count.le)
       _ = ε := by field_simp [count.ne']

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.neutral_kernel
#print axioms Green51CubicRelationRanks.neutral_probability
#print axioms Green51CubicRelationRanks.compressed_distance
