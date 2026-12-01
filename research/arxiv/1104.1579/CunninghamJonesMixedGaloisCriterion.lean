import CunninghamJonesCubicBankCriterion

/-! A degree criterion for the joint permutation action of a bank of quadratic and cubic polynomials. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial MulAction Finset JonesCubicShifts JonesJointFields
open scoped Classical
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K]

theorem joint_factorial_criterion (p : ι → K[X]) (A : Finset ι) (nz : (∏ i∈A,p i)≠0)
    (lower : ∏ i∈A,(p i).natDegree.factorial ∣ Module.finrank K (∏ i∈A,p i).SplittingField) :
    Function.Bijective (bankAction p A) ∧
      Module.finrank K (∏ i∈A,p i).SplittingField=∏ i∈A,(p i).natDegree.factorial := by
  classical
  let G := (∏ i∈A,p i).Gal
  let T := (i : A) → Equiv.Perm ((p i).rootSet (p i).SplittingField)
  have inj : Function.Injective (bankAction p A) := by
    intro x y h
    apply jointRestriction_injective p A nz
    funext i
    apply Gal.ext
    intro r hr
    exact congrArg Subtype.val (Equiv.congr_fun (congrFun h i) ⟨r,hr⟩)
  have cap : Nat.card T ≤ ∏ i∈A,(p i).natDegree.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_pi]
    calc
      _ ≤ ∏ i : A,(p i).natDegree.factorial := by
        apply prod_le_prod'
        intro i _
        rw [Fintype.card_perm]
        apply Nat.factorial_le
        simpa only [←Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using (p i).ncard_rootSet_le (p i).SplittingField
      _ = _ := by simpa only [attach_eq_univ] using (prod_attach A (fun i => (p i).natDegree.factorial))
  rw [splitting_rank_eq_card] at lower ⊢
  have pos : 0 < Nat.card G := Nat.card_pos
  have bounds := Nat.le_of_dvd pos lower
  have inc : Nat.card G ≤ Nat.card T := Nat.card_le_card_of_injective _ inj
  exact ⟨(Nat.bijective_iff_injective_and_card _).mpr ⟨inj,le_antisymm inc (cap.trans bounds)⟩,
    le_antisymm (inc.trans cap) bounds⟩

theorem subbank_degree_dvd (p : ι → K[X]) {S A : Finset ι} (sub : S⊆A) (nz : (∏ i∈A,p i)≠0) :
    Module.finrank K (∏ i∈S,p i).SplittingField ∣ Module.finrank K (∏ i∈A,p i).SplittingField := by
  have dv := prod_dvd_prod_of_subset S A p sub
  rw [splitting_rank_eq_card,splitting_rank_eq_card]
  exact Subgroup.card_dvd_of_surjective (Gal.restrictDvd dv) (Gal.restrictDvd_surjective dv nz)

#print axioms joint_factorial_criterion
#print axioms subbank_degree_dvd
end
end CunninghamChain.JonesMixedShiftFields
