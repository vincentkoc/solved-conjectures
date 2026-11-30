import Green53MinimalWordCoordinates

/-! # Hamming norm on the span of a shortest word -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold Green53CriticalPairCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical
local notation "F" => ZMod 2

theorem shortest_norm {d s m : ℕ} {A : Finset (Cube d)} {v : Fin s→Cube d}
    (short : shortest_word A v) (x : Cube s) (reach : combine v x∈m • A) : hammingNorm x≤ m := by
  classical
  let J := univ.filter fun j => x j=0
  have card : J.card+hammingNorm x=s := by
    simpa [J,hammingNorm] using
      (card_filter_add_card_filter_not (s:=univ) (p:=fun j : Fin s => x j=0))
  have eqn : ∑ j,v j=combine v x+∑ j∈J,v j := by
    rw [combine_apply,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases (show ∀ a:F,a=0 ∨ a=1 from by decide) (x j) with h|h <;> simp [h]
  by_contra! more
  apply short.2 (m+J.card) (by omega)
  rw [eqn,add_nsmul]
  exact add_mem_add reach (finite_sum_word J fun j _ => short.1 j)

theorem relation_norm {d s l : ℕ} {A : Finset (Cube d)} {v : Fin s→Cube d}
    (short : shortest_word A v) (E : (Cube s×Cube l)≃ₗ[F] Cube d) (coords : ∀ x,E (x,0)=combine v x)
    {I : Type*} (Y : I→Cube l) (X : I→Cube s) (mem : ∀ j,E (X j,Y j)∈A)
    (U : Finset I) (zero : ∑ j∈U,Y j=0) : hammingNorm (∑ j∈U,X j)≤U.card := by
  classical
  apply shortest_norm short
  rw [←coords,←zero,prod_mk_sum, map_sum]
  exact finite_sum_word U fun j _ => mem j

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.shortest_norm
#print axioms Green53SyndromeRelationSampling.relation_norm
