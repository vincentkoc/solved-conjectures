import Green51ReciprocalCubeSpectrum

/-! # An exact character moment from the number of reciprocal zeros -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem exact_moment (s : ℕ) {c : K} (hc : c≠0) :
    ((Fintype.card K:ℤ)-1)*moment s c =
      (Fintype.card K:ℤ)*(zeroCount K s:ℤ)-(Fintype.card K:ℤ)^(s+1) := by
  classical
  let Z : Finset K := univ.erase 0
  have split : (∑ a : K,moment s a)=moment s (0:K)+∑ a ∈ Z,moment s a :=
    (add_sum_erase _ (fun a : K => moment s a) (mem_univ (0:K))).symm
  have const : (∑ a ∈ Z,moment s a)=Z.card • moment s c := by
    calc _ = ∑ _ ∈ Z,moment s c := by
               apply sum_congr rfl
               intro a ha
               exact (moment_invariant s (mem_erase.mp ha).1).trans (moment_invariant s hc).symm
         _ = _ := sum_const _
  have count : Z.card+1=Fintype.card K := card_erase_add_one (mem_univ (0:K))
  have count' : (Z.card:ℤ)+1=(Fintype.card K:ℤ) := by exact_mod_cast count
  rw [orthogonal_moment,zero_frequency,const,nsmul_eq_mul] at split
  rw [show (Fintype.card K:ℤ)-1=Z.card by omega]
  linarith only [split]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.exact_moment
