import Green33ExceptionalTernaryExclusion
import Green33ExceptionalGolayBasis
import Mathlib.Algebra.Module.ZMod

/-! The unique additive group type that attains the even budget at the
exceptional order 243. -/
namespace Green33ExceptionalOrder
noncomputable section
open Finset
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem transport_basis {H:Type} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (e:H ≃+ G) (B:Finset H) (k:B.card≤22) (all:B+B=univ) :
    ∃ D:Finset G,D.card≤22 ∧ D+D=univ := by
  refine ⟨B.image e,?_,?_⟩
  · rw [card_image_of_injective _ e.injective];exact k
  apply eq_univ_iff_forall.mpr
  intro z
  have hz : e.symm z∈B+B := by rw [all];exact mem_univ _
  obtain ⟨a,ha,b,hb,ab⟩:=mem_add.mp hz
  apply mem_add.mpr
  refine ⟨e a,mem_image.mpr ⟨a,ha,rfl⟩,e b,mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
  rw [←map_add,ab,e.apply_symm_apply]

theorem exceptional_classification (order:Fintype.card G=243) :
    (∃ D:Finset G,D.card≤22 ∧ D+D=univ) ↔ Nonempty (G ≃+ Space) := by
  constructor
  · rintro ⟨D,small,full⟩
    let _ : Module (ZMod 3) G := AddCommGroup.zmodModule (exponent_three order D small full)
    have card := Module.card_eq_pow_finrank (K:=ZMod 3) (V:=G)
    rw [order,ZMod.card] at card
    have dim : Module.finrank (ZMod 3) G=5 :=
      Nat.pow_right_injective (by decide:2≤3) (show 3^Module.finrank (ZMod 3) G=3^5 from card.symm)
    have eq : Module.finrank (ZMod 3) G=Module.finrank (ZMod 3) Space := by simp [dim,Space]
    exact ⟨(Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq eq)).toAddEquiv⟩
  · rintro ⟨e⟩
    exact transport_basis e.symm golayLabels golay_basis.1.le golay_basis.2

#print axioms exceptional_classification
end
end Green33ExceptionalOrder
