import Erdos722PermutedLatinAxes
import Erdos722TwoAxisCubeCount
import Erdos722JointFillingProduct

/-! # Two independent translation directions on any common support of size two -/
namespace Erdos722.FourSymbolTranslations
open Equiv Finset PathTransport
open scoped Classical
noncomputable section

private theorem enumerate_axes : ∀ m : S → Bool, (univ.filter fun j => m j=true).card=2 →
    ∃ a b c d : S, Function.Injective (![a,b,c,d] : S → S) ∧
      ∀ j : S, m ((![a,b,c,d] : S → S) j)=decide (j=2 ∨ j=3) := by
  decide +kernel

theorem two_coordinate_count (u v : Word) (same : ∀ j, u j=0 ↔ v j=0)
    (indep : ∀ j, u j≠0 → u j≠v j) (size : (univ.filter (fun j => u j≠0)).card=2) :
    Nat.card (jointFixed u v)=576 := by
  let m (j : S) := decide (u j≠0)
  have sm : (univ.filter fun j => m j=true).card=2 := by simpa [m] using size
  obtain ⟨a,b,c,d,inj,pat⟩ := enumerate_axes m sm
  let π := Equiv.ofBijective (![a,b,c,d] : S → S) ⟨inj,Finite.surjective_of_injective inj⟩
  have law (j : S) : u (π j)≠0 ↔ j=2 ∨ j=3 := by
    have e := pat j
    change decide (u (π j)≠0)=decide (j=2 ∨ j=3) at e
    exact decide_eq_decide.mp e
  let dir (t : S) (j : S) : S := if u j=0 then 0 else t
  have normal (t : S) : dir t ∘ π=axisPair t := by
    funext j
    have z : u (π j)=0 ↔ ¬(j=2 ∨ j=3) := by simpa using not_congr (law j)
    simp only [Function.comp_apply,dir,z]
    fin_cases j <;> simp [axisPair]
  rw [normalize_supported_pair u v same indep]
  change Nat.card (jointFixed (dir 2) (dir 1))=_
  have eq := joint_axes_congr π.symm (dir 2) (dir 1)
  rw [Equiv.symm_symm,normal,normal] at eq
  exact eq.symm.trans basis_pair_count

theorem two_fibre_directions (t u : Assignment) (same : ∀ j, t j=0 ↔ u j=0)
    (indep : ∀ j, t j≠0 → t j≠u j) (size : (univ.filter (fun j => t j≠0)).card=2) :
    localPair t u=576 := by
  let sym (a : Assignment) (j : S) := symbolDirection (a j)
  have z (a : Assignment) (j : S) : sym a j=0 ↔ a j=0 :=
    symbolDirection.injective.eq_iff' symbol_direction_zero
  have eq : localPair t u=Nat.card (jointFixed (sym t) (sym u)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q => and_congr (fibre_fixed_iff t q) (fibre_fixed_iff u q))
  rw [eq]
  exact two_coordinate_count _ _ (fun j => (z t j).trans ((same j).trans (z u j).symm))
    (fun j h e => indep j (fun zero => h ((z _ _).mpr zero)) (symbolDirection.injective e))
    (by simpa only [ne_eq,z] using size)

#print axioms two_coordinate_count
#print axioms two_fibre_directions
end
end Erdos722.FourSymbolTranslations
