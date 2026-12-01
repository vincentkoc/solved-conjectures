import Green51TripleCubicMaskFormula
import Green51TripleCubicRankMetric
import Green51BinaryRankTripleOperations

/-! # relative ranks for three independent additive perturbations -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51CompressedCubicRows
open scoped Classical BigOperators

namespace Green51TripleCubicSpectra

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def differenceMap (L : K →ₗ[F] (Fin 3 → K)) (i j : Fin 3) : K →ₗ[F] K :=
  (LinearMap.proj i).comp L+(LinearMap.proj j).comp L

def PairRanks (L : K →ₗ[F] (Fin 3 → K)) (a b c : ℕ) : Prop :=
  rankOf (differenceMap L 0 1)=a ∧ rankOf (differenceMap L 0 2)=b ∧ rankOf (differenceMap L 1 2)=c

theorem image_of_pair (u : K) (nu : u≠0) (L : K →ₗ[F] (Fin 3 → K)) {i j : Fin 3} (hij : i≠j) :
    orderOfImage (fun _ : Fin 3 => u) L {i,j}=2^rankOf (differenceMap L i j) := by
  classical
  have inj : Function.Injective (fun x : K => x/u) := fun x y h => (div_left_inj' nu).mp h
  have sets : univ.image (fun h : K => ∑ e∈({i,j} : Finset (Fin 3)),(L h) e/u)=
      (univ.image (differenceMap L i j)).image (fun y => y/u) := by
    rw [image_image]
    apply image_congr
    intro h _
    simp only [Finset.sum_pair hij,differenceMap,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      Function.comp_apply,add_div]
  rw [orderOfImage,sets,card_image_of_injective _ inj]
  exact image_power _

theorem third_difference (L : K →ₗ[F] (Fin 3 → K)) :
    differenceMap L 0 1+differenceMap L 0 2=differenceMap L 1 2 := by
  ext x
  change (L x 0+L x 1)+(L x 0+L x 2)=L x 1+L x 2
  linear_combination CharTwo.add_self_eq_zero (L x 0)

theorem pair_ranks_fit (L : K →ₗ[F] (Fin 3 → K)) {a b c : ℕ} (r : PairRanks L a b c) : Fits K a b c := by
  exact ⟨differenceMap L 0 1,differenceMap L 0 2,r.1,r.2.1,(congrArg rankOf (third_difference L)).trans r.2.2⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.image_of_pair
#print axioms Green51TripleCubicSpectra.third_difference
#print axioms Green51TripleCubicSpectra.pair_ranks_fit
