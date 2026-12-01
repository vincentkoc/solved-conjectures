import Green51CubicPairShearRanks

/-! # bounding every surviving character by its relative rank -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks
open scoped BigOperators Classical

namespace Green51TripleCubicSpectra

theorem rank_cap {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] (u : K) (nu : u≠0)
    {L : K →ₗ[F] (Fin 3 → K)} {a b c R : ℕ} (r : PairRanks L a b c) (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R) :
    respects (fun _ : Fin 3 => u) L R := by
  intro S rel
  have cases : ∀ S : Finset (Fin 3),S=∅ ∨ S={0} ∨ S={1} ∨ S={2} ∨
    S={0,1} ∨ S={0,2} ∨ S={1,2} ∨ S=univ := by decide
  change orderOfImage _ _ _ ≤ _
  rcases cases S with h|h|h|h|h|h|h|h <;> subst S
  · simpa [orderOfImage,Finset.image_const Finset.univ_nonempty] using Nat.one_le_two_pow (n := R)
  · exact False.elim ((inv_ne_zero nu) (by simpa only [sum_singleton] using rel))
  · exact False.elim ((inv_ne_zero nu) (by simpa only [sum_singleton] using rel))
  · exact False.elim ((inv_ne_zero nu) (by simpa only [sum_singleton] using rel))
  · rw [image_of_pair u nu L (by decide : (0:Fin 3)≠1),r.1]
    exact Nat.pow_le_pow_right (by decide) ha
  · rw [image_of_pair u nu L (by decide : (0:Fin 3)≠2),r.2.1]
    exact Nat.pow_le_pow_right (by decide) hb
  · rw [image_of_pair u nu L (by decide : (1:Fin 3)≠2),r.2.2]
    exact Nat.pow_le_pow_right (by decide) hc
  · exact False.elim ((inv_ne_zero nu) (by simpa only [Fin.sum_univ_three,CharTwo.add_self_eq_zero,zero_add,add_zero] using rel))

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.rank_cap
