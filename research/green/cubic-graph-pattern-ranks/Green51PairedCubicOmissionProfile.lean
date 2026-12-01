import Green51CubicGraphPatternLaw

/-! # two graphs with the same cubic coefficient -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

theorem four_masks (f : Finset (Fin 2) → ℝ) : ∑ S,f S=f ∅+f {0}+f {1}+f univ := by
  rw [show (univ : Finset (Finset (Fin 2)))={∅,{0},{1},(univ : Finset (Fin 2))} by decide]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  ring

theorem pair_model {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] (u : K) (nu : u≠0)
    (L : K →ₗ[F] (Fin 2 → K)) (w : Fin 2 → F) :
    explicitProfile (fun _ : Fin 2 => u) L (w-parityVector K (Fin 2)) =
      (1+(sign (w 0+w 1):ℝ)/(orderOfImage (fun _ : Fin 2 => u) L univ:ℝ))/4 := by
  classical
  have em : orderOfImage (fun _ : Fin 2 => u) L ∅=1 := by simp [orderOfImage,Finset.image_const Finset.univ_nonempty]
  have inv : u⁻¹≠0 := inv_ne_zero nu
  have word : (w-parityVector K (Fin 2)) 0+(w-parityVector K (Fin 2)) 1=w 0+w 1 := by
    change w 0-(Algebra.trace F K 1+1)+(w 1-(Algebra.trace F K 1+1))=_
    have double := CharTwo.add_self_eq_zero (Algebra.trace F K 1+1)
    linear_combination -double
  rw [explicitProfile,four_masks]
  simp only [sum_empty,ite_true,em,Nat.cast_one,div_one,Green51FibreBalance.sign_zero,Int.cast_one,
    sum_singleton,if_neg inv,Fin.sum_univ_two,CharTwo.add_self_eq_zero,word,Fintype.card_fin]
  norm_num

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.four_masks
#print axioms Green51CubicRelationRanks.pair_model
