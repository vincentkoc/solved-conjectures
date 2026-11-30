import Green53ShortestQuotientWords
import Green53QuotientFrameTransport

/-! # Coordinates adapted to a shortest quotient word -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold Green53CriticalPairCodimension
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem minimal_injective {d s : ℕ} {A : Finset (Cube d)} {v : Fin s→Cube d}
    (short : shortest_word A v) : Function.Injective (combine v) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  change x=0
  by_contra nonzero
  let J := univ.filter fun j => x j=0
  have not_all : J≠univ := by
    intro all
    apply nonzero
    funext j
    exact (mem_filter.mp (show j∈J by rw [all]; exact mem_univ _)).2
  have less : J.card< s := by simpa using card_lt_card (ssubset_univ_iff.mpr not_all)
  have origin := LinearMap.mem_ker.mp hx
  have eqn : ∑ j,v j=∑ j∈J,v j := by
    have dec : ∑ j,v j=combine v x+∑ j∈J,v j := by
      rw [combine_apply,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rcases (show ∀ a:F,a=0 ∨ a=1 from by decide) (x j) with h|h <;> simp [h]
    simpa [origin] using dec
  exact short.2 _ less (eqn ▸ finite_sum_word J (fun j _ => short.1 j))

theorem shortest_coordinates {d s : ℕ} {A : Finset (Cube d)} {v : Fin s→Cube d}
    (short : shortest_word A v) :
    s≤d ∧ ∃ e : (Cube s×Cube (d-s))≃ₗ[F] Cube d,∀ x,e (x,0)=combine v x := by
  classical
  let J := combine v
  obtain ⟨L,split⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (minimal_injective short))
  have onto : Function.Surjective L := fun x => ⟨J x,LinearMap.congr_fun split x⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at dim
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  let H : Cube (d-s)≃ₗ[F] L.ker := LinearEquiv.ofFinrankEq _ _ (by simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; omega)
  let coord := quotient_coordinates L J split
  let e := ((LinearEquiv.refl F (Cube s)).prodCongr H).trans coord.symm
  exact ⟨by omega,e,fun x => by simp [e,coord,quotient_coordinates,J]⟩

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.minimal_injective
#print axioms Green53SectionMaskCodimension.shortest_coordinates
