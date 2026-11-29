import Green53ExactQuadraticColourMenus
import Green53SharpColourDeletions

/-! # Sharp counts for choosing or deleting cells in balanced quadratic partitions -/

open scoped Pointwise

open Green53QuadraticProfiles Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2

theorem sharp_quadratic_tests (s : ℕ) (hs : 0<s) :
    ∃ k, 2*k=s*(s+1) ∧ ∀ r n, 0<r → r*k≤n →
      ∃ (q : Binary n → Fin r → Binary s) (H : Submodule F (Binary n)),
        (∀ i j,Degree 2 (fun x => q x i j)) ∧
        (∀ y,Nat.card (cell q y)*2^(r*s)=2^n) ∧ Module.finrank F H+r*k=n ∧
        (∀ Y : Finset (Fin r → Binary s), selected_doubles q (Y : Set _)=(H : Set _) → s≤Y.card) ∧
        (∃ Y : Finset (Fin r → Binary s), Y.card=s ∧ selected_doubles q (Y : Set _)=(H : Set _)) ∧
        (∀ Y : Finset (Fin r → Binary s), (2^(r*s)-Y.card)*2^s < 2*2^(r*s) →
          selected_doubles q (Y : Set _)=(H : Set _)) ∧
        ∃ Y : Finset (Fin r → Binary s), (2^(r*s)-Y.card)*2^s=2*2^(r*s) ∧
          selected_doubles q (Y : Set _)≠(H : Set _) := by
  classical
  obtain ⟨k,size,models⟩ := exact_quadratic_menus s hs
  refine ⟨k,size,fun r n hr hn => ?_⟩
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨q,tag,H,deg,bal,pairs,rare,dim,types⟩ := models r n hn
  have bit : Nat.card (Binary s)=2^s := by simp [Binary,Nat.card_eq_fintype_card]
  have total : Nat.card (Fin r → Binary s)=2^(r*s) := by
    simp [Binary,Nat.card_eq_fintype_card,pow_mul,Nat.mul_comm]
  have onto : Function.Surjective tag := by
    intro i
    obtain ⟨a,_,_,ha,_⟩ := pairs i
    exact ⟨a,ha⟩
  obtain ⟨least,⟨S,card,good⟩⟩ := minimum_selection (ι:=Fin r) tag onto
  obtain ⟨robust,⟨T,budget,bad⟩⟩ := sharp_type_deletions (ι:=Fin r) tag pairs rare
  refine ⟨q,H,deg,fun y => ?_,dim,?_,⟨S,by simpa using card,(types _).mpr good⟩,?_,T,?_,?_⟩
  · change Nat.card {x // q x=y} * 2^(r*s)=2^n
    have eq' := bal y
    simpa only [total,show Nat.card (Binary n)=2^n by simp [Binary,Nat.card_eq_fintype_card]]
      using eq'
  · intro Y eq'
    simpa using least Y ((types _).mp eq')
  · intro Y few
    exact (types _).mpr (robust Y (by simpa only [deletion_budget,total,bit] using few))
  · simpa only [deletion_budget,total,bit] using budget
  · exact fun h => bad ((types _).mp h)

end Green53ColourProducts

#print axioms Green53ColourProducts.sharp_quadratic_tests
