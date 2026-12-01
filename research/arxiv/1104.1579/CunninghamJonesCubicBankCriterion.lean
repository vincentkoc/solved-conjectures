import CunninghamJonesThreeLetterActions
import CunninghamJonesJointRestrictions

/-! A bank of irreducible cubics has full joint symmetric action exactly when its splitting
degree contains the largest possible power of two. -/
namespace CunninghamChain.JonesCubicShifts
open Polynomial MulAction JonesJointFields
open scoped Classical
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K]

def bankAction (p : ι → K[X]) (A : Finset ι) :
    (∏ i∈A,p i).Gal →* ((i : A) → Equiv.Perm ((p i).rootSet (p i).SplittingField)) :=
  MonoidHom.pi (fun i => (toPermHom (p i).Gal _).comp
    (Gal.restrictDvd (Finset.dvd_prod_of_mem p i.2)))

theorem cubic_bank_criterion (p : ι → K[X]) (A : Finset ι)
    (irr : ∀ i∈A,Irreducible (p i)) (deg : ∀ i∈A,(p i).natDegree=3) :
    (2^A.card ∣ Module.finrank K (∏ i∈A,p i).SplittingField) ↔
      Function.Bijective (bankAction p A) ∧ Module.finrank K (∏ i∈A,p i).SplittingField=6^A.card := by
  classical
  constructor
  · intro power
    let B := ∏ i∈A,p i
    have nz : B≠0 := Finset.prod_ne_zero_iff.mpr (fun i hi => (irr i hi).ne_zero)
    have faithful (i : A) : Function.Injective (toPermHom (p i).Gal ((p i).rootSet (p i).SplittingField)) := by
      intro a b h
      apply Gal.ext
      intro x hx
      exact congrArg Subtype.val (Equiv.congr_fun h ⟨x,hx⟩)
    have inj : Function.Injective (bankAction p A) := by
      intro x y eq
      apply jointRestriction_injective p A nz
      funext i
      exact faithful i (congrFun eq i)
    let e (i : A) := Fintype.equivFinOfCardEq
      ((card_rootSet_eq_natDegree (irr i i.2).separable (SplittingField.splits (p i))).trans (deg i i.2))
    have exc (i : A) : ∃ v : B.Gal,((bankAction p A) v i)^2≠1 := by
      let l := Gal.restrictDvd (Finset.dvd_prod_of_mem p i.2)
      have three := Gal.prime_degree_dvd_card (irr i i.2) (by rw [deg i i.2];decide)
      rw [deg i i.2] at three
      exact moved_by_square l (Gal.restrictDvd_surjective _ nz) _ (faithful i) three
    have card : 2^Fintype.card A ∣ Nat.card B.Gal := by
      simpa only [Fintype.card_coe,←JonesJointFields.splitting_rank_eq_card] using power
    obtain ⟨bij,rank⟩ := from_three_letter_actions (bankAction p A) e inj card exc
    exact ⟨bij,by simpa only [JonesJointFields.splitting_rank_eq_card,Fintype.card_coe] using rank⟩
  · rintro ⟨_,eq⟩
    rw [eq]
    exact pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) _

#print axioms cubic_bank_criterion
end
end CunninghamChain.JonesCubicShifts
