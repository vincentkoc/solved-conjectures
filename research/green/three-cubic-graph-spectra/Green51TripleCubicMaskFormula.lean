import Green51IndependentCubicPatternCounts

/-! # the three pair characters on equal-coefficient cubic graphs -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51CubicRelationRanks
open scoped Classical BigOperators

namespace Green51TripleCubicSpectra

theorem eight_masks (f : Finset (Fin 3) → ℝ) :
    ∑ S,f S=f ∅+f {0}+f {1}+f {2}+f {0,1}+f {0,2}+f {1,2}+f univ := by
  rw [show (univ : Finset (Finset (Fin 3)))={∅,{0},{1},{2},{0,1},{0,2},{1,2},(univ : Finset (Fin 3))} by decide]
  repeat' rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

theorem triple_model {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] (u : K) (nu : u≠0)
    (L : K →ₗ[F] (Fin 3 → K)) (w : Fin 3 → F) :
    explicitProfile (fun _ : Fin 3 => u) L (w-parityVector K (Fin 3)) =
    (1+(sign (w 0+w 1):ℝ)/(orderOfImage (fun _ : Fin 3 => u) L {0,1}:ℝ)
      +(sign (w 0+w 2):ℝ)/(orderOfImage (fun _ : Fin 3 => u) L {0,2}:ℝ)
      +(sign (w 1+w 2):ℝ)/(orderOfImage (fun _ : Fin 3 => u) L {1,2}:ℝ))/8 := by
  classical
  have em : orderOfImage (fun _ : Fin 3 => u) L ∅=1 := by simp [orderOfImage,Finset.image_const Finset.univ_nonempty]
  have inv : u⁻¹≠0 := inv_ne_zero nu
  have word (i j : Fin 3) : (w-parityVector K (Fin 3)) i+(w-parityVector K (Fin 3)) j=w i+w j := by
    change w i-(Algebra.trace F K 1+1)+(w j-(Algebra.trace F K 1+1))=_
    have double := CharTwo.add_self_eq_zero (Algebra.trace F K 1+1)
    linear_combination -double
  rw [explicitProfile,eight_masks]
  simp only [sum_empty,ite_true,em,Nat.cast_one,div_one,Green51FibreBalance.sign_zero,Int.cast_one,
    sum_singleton,if_neg inv,sum_insert (by decide : (0:Fin 3)∉({1}:Finset (Fin 3))),
    sum_insert (by decide : (0:Fin 3)∉({2}:Finset (Fin 3))),sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),
    sum_singleton,Fin.sum_univ_three,CharTwo.add_self_eq_zero,zero_add,add_zero,word,Fintype.card_fin]
  norm_num

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.eight_masks
#print axioms Green51TripleCubicSpectra.triple_model
