import Erdos722SubfieldEmbeddingRange
import Erdos722FieldImagesOfSublines

/-! Factor an embedding with normalized subfield image through an actual
field embedding and a permutation of its source line. -/
namespace Erdos722.SublineEmbeddings
open OnePoint SublinePencils TwoPunctures
variable {K L : Type*} [Field K] [Field L]

theorem same_range_factor {X Y Z : Type*} (u : X ↪ Z) (i : Y ↪ Z) (h : Set.range u=Set.range i) :
    ∃ v : X ≃ Y,∀ x,i (v x)=u x := by
  let v := ((Equiv.ofInjective u u.injective).trans (Equiv.setCongr h)).trans
    (Equiv.ofInjective i i.injective).symm
  exact ⟨v,fun x ↦ Equiv.apply_ofInjective_symm i.injective _⟩

omit [Field K] in
theorem subfield_range_eq (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞) (S : Subfield L)
    (hs : ∀ x : L,x∈S ↔ x∈affineImage u) : Set.range u=Set.range (fieldEmbedding S.subtype) := by
  ext p
  cases p with
  | infty => exact iff_of_true ⟨∞,hi⟩ ⟨∞,rfl⟩
  | coe x =>
    change x∈affineImage u ↔ _
    rw [←hs]
    constructor
    · intro hx
      exact ⟨↑(⟨x,hx⟩ : S),rfl⟩
    · rintro ⟨p,hp⟩
      cases p with
      | infty => exact ((infty_ne_coe x) hp).elim
      | coe y => exact (coe_eq_coe.mp hp : (y:L)=x) ▸ y.property

variable [Fintype K] [Fintype L]

theorem factor_subfield_range (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞) (S : Subfield L)
    (hs : ∀ x : L,x∈S ↔ x∈affineImage u) :
    ∃ (f : K →+* L) (v : Equiv.Perm (OnePoint K)),u=v.toEmbedding.trans (fieldEmbedding f) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨k,hk⟩ := same_range_factor u (fieldEmbedding S.subtype) (subfield_range_eq u hi S hs)
  have card := Fintype.card_congr k
  change Fintype.card (Option K)=Fintype.card (Option S) at card
  simp only [Fintype.card_option,Nat.add_right_cancel_iff] at card
  let e := FiniteField.ringEquivOfCardEq card
  let v := k.trans e.symm.toEquiv.optionCongr
  refine ⟨S.subtype.comp e.toRingHom,v,Function.Embedding.ext fun p ↦ ?_⟩
  rw [←hk p]
  change fieldEmbedding S.subtype (k p)=fieldEmbedding (S.subtype.comp e.toRingHom) (e.symm.toEquiv.optionCongr (k p))
  cases k p with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (congrArg Subtype.val (e.apply_symm_apply x)).symm

#print axioms same_range_factor
#print axioms subfield_range_eq
#print axioms factor_subfield_range
end Erdos722.SublineEmbeddings
