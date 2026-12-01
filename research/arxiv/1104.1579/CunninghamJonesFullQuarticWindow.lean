import CunninghamJonesFourLetterBankCriterion
import CunninghamJonesQuarticResolventBank
import CunninghamJonesQuarticWindowDiscriminants

/-! Unconditional full direct-product action on the actual roots of all Jones quartics in an explicit shift window. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset MulAction JonesCubicShifts JonesJointFields
open scoped Classical
noncomputable section

theorem full_of_independent_resolvents (u : ℕ) (A : Finset ℕ)
    (free : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ k∈B,disc u k)) :
    Function.Bijective (bankAction (fibre u) A) ∧
      Module.finrank ℚ (∏ k∈A,fibre u k).SplittingField=24^A.card := by
  classical
  let P := ∏ k∈A,fibre u k
  let f := bankAction (fibre u) A
  have nz : P≠0 := prod_ne_zero_iff.mpr (fun k _ => (fibre_data u k).1.ne_zero)
  let e (i : A) := Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree (fibre_data u i).1.separable (SplittingField.splits (fibre u i))).trans
      (fibre_data u i).2.1)
  let T := MulEquiv.piCongrRight (fun i : A => (e i).permCongrHom)
  let w := T.toMonoidHom.comp f
  have inj : Function.Injective f := by
    intro x y eq
    apply jointRestriction_injective _ A nz
    funext i
    exact (fibre_data u i).2.2.1 (congrFun eq i)
  have onto (i : A) : Function.Surjective (fun p => w p i) := by
    let l := Gal.restrictDvd (dvd_prod_of_mem (fibre u) i.property)
    exact (e i).permCongrHom.surjective.comp ((fibre_data u i).2.2.2.comp (Gal.restrictDvd_surjective _ nz))
  obtain ⟨three,twos,q,surj⟩ := bank_inputs u A free
  have full := four_letter_criterion w (T.injective.comp inj) onto (by simpa only [Fintype.card_coe] using three)
    q surj (by simpa only [Fintype.card_coe] using twos)
  refine ⟨⟨inj,fun v => ?_⟩,?_⟩
  · obtain ⟨g,hg⟩ := full.1.2 (T v)
    exact ⟨g,T.injective hg⟩
  · simpa only [splitting_rank_eq_card,Fintype.card_coe] using full.2

theorem quartic_shift_fields {H u : ℕ} (A : Finset ℕ) (inside : ∀ k∈A,k≤H)
    (large : 1024*(H+1)^2≤2*u+1) :
    Function.Bijective (bankAction (fibre u) A) ∧
      Module.finrank ℚ (∏ k∈A,fibre u k).SplittingField=24^A.card :=
  full_of_independent_resolvents u A (fun _ sub ne => window_discriminants ne (fun k hk => inside k (sub hk)) large)

/-- The compositum has the product degree for all shifts from zero through H, with no exceptional large odd exponent. -/
theorem full_quartic_window {H u : ℕ} (large : 1024*(H+1)^2≤2*u+1) :
    Function.Bijective (bankAction (fibre u) (range (H+1))) ∧
      Module.finrank ℚ (∏ k∈range (H+1),fibre u k).SplittingField=24^(H+1) := by
  simpa only [card_range] using quartic_shift_fields (range (H+1))
    (fun k hk => by have := mem_range.mp hk;omega) large

#print axioms full_of_independent_resolvents
#print axioms quartic_shift_fields
#print axioms full_quartic_window
end
end CunninghamChain.JonesQuarticBanks
