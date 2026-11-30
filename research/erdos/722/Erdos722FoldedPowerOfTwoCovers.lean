import Erdos722FoldedExactIntersectionProfile
import Erdos722FoldedMultiplicityCounts
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.Finite.GaloisField

/-! A labelled cover of all quadruples with exact pairwise intersections. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical

/-- Every positive binary extension degree supplies a cover on the canonical finite type.
It consists of distinct complete Steiner quadruple systems from order eight onward. -/
theorem power_of_two_cover (d : ℕ) (hd : 0 < d) :
    ∃ D : OnePoint (Fin (2^d)) → Finset (Finset (Fin (2^d))),
      (∀ t, (D t).IsBlockDesign 3 4) ∧ (3 ≤ d → Function.Injective D) ∧
      (∀ B : Finset (Fin (2^d)), B.card = 4 →
        let n := (univ.filter fun t ↦ B ∈ D t).card
        n = 1 ∨ n = 2 ∨ (Even d ∧ n = 5)) ∧
      (Even d → (univ.filter fun B : Finset (Fin (2^d)) ↦
        B.card = 4 ∧ (univ.filter fun t ↦ B ∈ D t).card = 5).IsBlockDesign 2 4) ∧
      (∀ t : Fin (2^d), 3*(D ∞ ∩ D (↑t)).card = if Even d then 2^d-1 else 0) ∧
      ∀ s t : Fin (2^d), s ≠ t →
        3*(D (↑s) ∩ D (↑t)).card = if Even d then 2^d-1 else 2^d-2 := by
  classical
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite F
  have cardF : Fintype.card F = 2^d :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 d hd.ne')
  let e : Fin (2^d) ≃ F := Fintype.equivOfCardEq ((Fintype.card_fin _).trans cardF.symm)
  let : Field (Fin (2^d)) := e.field
  let : CharP (Fin (2^d)) 2 := (e.ringEquiv.toRingHom.charP_iff e.injective 2).mpr inferInstance
  have hq := Fintype.card_fin (2^d)
  refine ⟨row,row_design,?_,?_,?_,?_,?_⟩
  · intro h
    apply rows_injective
    rw [hq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h
  · intro B hc
    rcases one_two_five B hc with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hh := five_exists_iff.mp ⟨B,hc,h⟩
      rw [hq,parity_divisibility] at hh
      exact Or.inr (Or.inr ⟨hh,h⟩)
  · intro he
    exact five_design (K := Fin (2^d)) (by simpa only [hq,parity_divisibility] using he)
  · exact fun t ↦ (field_pair_profiles hq t).1
  · exact fun s t hs ↦ (field_pair_profiles hq t).2 s hs

#print axioms power_of_two_cover
end Erdos722.FoldedSystems
