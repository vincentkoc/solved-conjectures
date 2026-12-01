import CunninghamJonesEvenDiscriminantRelations
import CunninghamJonesDiscriminantFieldDivisor

/-! At every late odd exponent the products of one anchor discriminant with
the other discriminants form an independent family of size one less. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset Filter
open scoped Classical
noncomputable section

theorem cancel_square_factor {x a : ℚ} (an : a≠0) (sq : IsSquare (x*a^2)) : IsSquare x := by
  obtain ⟨z,h⟩ := sq
  refine ⟨z/a,?_⟩
  field_simp
  linear_combination h

theorem anchor_independent {d : ℕ → ℚ} {A : Finset ℕ} {a : ℕ} (ha : a∈A) (nz : d a≠0)
    (free : ∀ B⊆A, B.Nonempty → Even B.card → ¬IsSquare (∏ k ∈ B,d k)) :
    ∀ B⊆A.erase a, B.Nonempty → ¬IsSquare (∏ k ∈ B,(d a*d k)) := by
  intro B sub ne sq
  have bs := sub.trans (erase_subset a A)
  have out : a∉B := fun h => notMem_erase _ _ (sub h)
  rw [Finset.prod_mul_distrib,prod_const] at sq
  rcases Nat.even_or_odd B.card with ev|od
  · obtain ⟨j,hj⟩ := ev
    apply free B bs ne ⟨j,hj⟩
    apply cancel_square_factor (pow_ne_zero j nz)
    rw [hj,pow_add] at sq
    convert sq using 1;ring
  · obtain ⟨j,hj⟩ := od
    have even : Even (insert a B).card := by rw [card_insert_of_notMem out,hj];exact ⟨j+1,by omega⟩
    apply free (insert a B) (insert_subset ha bs) (insert_nonempty _ _) even
    rw [prod_insert out]
    apply cancel_square_factor (pow_ne_zero j nz)
    rw [hj,pow_succ,show 2*j=j+j by omega,pow_add] at sq
    convert sq using 1;ring

theorem eventually_nonzero_actual {n : ℕ} (hn : 1<n) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t → actualDisc n t a≠0 := by
  let B : Finset ℕ := {a,a+1}
  have size : B.card=2 := by simp [B]
  have cap := eventual_even_relation_free (A:=B) hn (by simp [B]) (by rw [size];decide)
  filter_upwards [cap] with t h
  intro odd zero
  apply h odd
  simp [B,zero]

theorem cofinite_anchor_degree {n : ℕ} (hn : 1<n) {A : Finset ℕ} {a : ℕ} (ha : a∈A) :
    ∀ᶠ t : ℕ in atTop, Odd t →
      Module.finrank ℚ (∏ k ∈ A.erase a,resolver ((actualDisc n t a:ℚ)*actualDisc n t k)).SplittingField=
        2^(A.card-1) := by
  filter_upwards [eventually_nonzero_actual hn a,even_subbanks hn A] with t nz free
  intro odd
  have ev (B : Finset ℕ) (sub : B⊆A) (ne : B.Nonempty) (e : Even B.card) :
      ¬IsSquare (∏ k∈B,(actualDisc n t k:ℚ)) := by
    rw [←Int.cast_prod,Rat.isSquare_intCast_iff]
    exact free odd B sub ne e
  have no := anchor_independent (d:=fun k => (actualDisc n t k:ℚ)) ha
    (by exact_mod_cast nz odd) ev
  simpa only [card_erase_of_mem ha] using resolver_degree no

#print axioms cofinite_anchor_degree
end
end CunninghamChain.JonesDiscriminantRank
