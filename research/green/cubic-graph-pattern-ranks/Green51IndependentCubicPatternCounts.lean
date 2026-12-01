import Green51PairedCubicGraphFrequency
import Green51UniformCubicRowCounts

/-! # independent reciprocal directions distribute every pattern exactly -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

theorem independent_rows {I K : Type*} [Fintype I] [Field K] [Fintype K] [CharP K 2] [Algebra F K] [DecidableEq K]
    (u z : I → K) (L : K →ₗ[F] (I → K)) (nu : ∀ i,u i≠0)
    (indep : ∀ S : Finset I,(∑ i∈S,(u i)⁻¹)=0 → S=∅) {h : K} (nh : h≠0) (w : I → F) :
    (univ.filter (fun y => membershipWord (fun i => shear (u i) (coord L i) (z i)) (h,y)=w)).card*
      2^Fintype.card I=Fintype.card K := by
  classical
  let A := rightMap u 0 0
  have surj : Function.Surjective A := by
    intro v
    apply (right_range u 0 0 v).mpr
    intro S rel
    rw [indep S rel,sum_empty]
  have rk : Module.finrank F A.range=Fintype.card I := by
    rw [LinearMap.range_eq_top.mpr surj,finrank_top]
    simp
  have rank := A.finrank_range_add_finrank_ker
  rw [rk] at rank
  have ok (S : Finset I) (rel : (∑ i∈S,(u i)⁻¹)=0) :
      (∑ i∈S,(w i-flag u (coord L) h 0 i))=0 := by rw [indep S rel,sum_empty]
  have count := count_signatures u (coord L) nh w
  rw [if_pos ok] at count
  have counts : (univ.filter (fun y => membershipWord (fun i => shear (u i) (coord L i) (z i)) (h,y)=w)).card =
      2^Module.finrank F A.ker := by
    refine Eq.trans ?_ count
    apply congrArg Finset.card
    ext y
    simp only [mem_filter,word_eq,hit_word_eq u z L nu nh]
  rw [counts,←pow_add,add_comm,rank,Module.card_eq_pow_finrank (K := F),ZMod.card]

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.independent_rows
