import CunninghamJonesDiscriminantExtension
import CunninghamJonesCompositumDegree
import CunninghamJonesJointPencilDegree

/-! Each independent quadratic discriminant doubles the splitting degree; the
induction carries independence over the field obtained at the preceding step. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial Finset JonesMonodromy JonesJointFields
open scoped Classical
noncomputable section
universe u

theorem independent_quadratic_degree (A : Finset ℕ) :
    ∀ (K : Type u) [Field K] [CharZero K] (c : ℕ → K),
      (∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ b ∈ B,quadDisc (c b))) →
      Module.finrank K (∏ b ∈ A,monicQuad (c b)).SplittingField=2^A.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro K _ _ c _
    rw [Finset.prod_empty,Finset.card_empty,pow_zero,splitting_rank_eq_card]
    exact Nat.card_unique
  | @insert a A fresh ih =>
    intro K _ _ c independent
    let d := quadDisc (c a)
    have nonsquare : ¬ IsSquare d := by
      simpa only [Finset.prod_singleton] using independent {a}
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a A)) (Finset.singleton_nonempty a)
    let : Fact (∀ r : K, r^2 ≠ d+0*r) :=
      ⟨fun r eq => nonsquare ⟨r,by simpa only [zero_mul,add_zero,pow_two] using eq.symm⟩⟩
    let E := QuadraticAlgebra K d 0
    let j := algebraMap K E
    let : IsSplittingField K E (monicQuad (c a)) := quadratic_presentation (c a)
    have next : ∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ b ∈ B,quadDisc (j (c b))) := by
      intro B sub ne sq
      have id : (∏ b ∈ B,quadDisc (j (c b))) = j (∏ b ∈ B,quadDisc (c b)) := by
        simp only [map_prod,quadDisc,map_sub,map_one,map_mul,map_ofNat]
      rw [id] at sq
      rcases square_descends sq with old | both
      · exact independent B (sub.trans (Finset.subset_insert a A)) ne old
      · have nope := independent (insert a B) (Finset.insert_subset_insert a sub) (Finset.insert_nonempty a B)
        apply nope
        rwa [Finset.prod_insert (fun h => fresh (sub h))]
    have smaller := ih E (fun b => j (c b)) next
    let g := ∏ b ∈ A,monicQuad (c b)
    have gn : g ≠ 0 := prod_ne_zero_iff.mpr (fun b _ => quad_ne_zero (c b))
    have rel := two_stage_splitting_degree (monicQuad (c a)) g (quad_ne_zero _) gn E
    have gm : g.map j=∏ b ∈ A,monicQuad (j (c b)) := by simp [g,monicQuad,Polynomial.map_prod]
    change Module.finrank K E * Module.finrank E (g.map j).SplittingField=_ at rel
    rw [gm,smaller,QuadraticAlgebra.finrank_eq_two] at rel
    rw [Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh,pow_succ]
    simpa only [Nat.mul_comm] using rel.symm

#print axioms independent_quadratic_degree
end
end CunninghamChain.JonesQuadraticShifts
