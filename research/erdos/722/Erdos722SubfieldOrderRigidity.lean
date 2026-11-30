import Erdos722TwoHoleSublineCriterion
import Mathlib.FieldTheory.Finite.GaloisField

/-! Cardinalities and realization of all projective subfield lines. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K F : Type*} [Field K] [DecidableEq K] [Field F]

omit [DecidableEq K] in
theorem map_overField (f : F →+* K) (p : OnePoint K) :
    (∃ x : OnePoint F,x.map f=p) ↔ overField f.fieldRange p := by
  cases p with
  | infty => exact iff_of_true ⟨∞,rfl⟩ trivial
  | coe a =>
    constructor
    · rintro ⟨x,h⟩
      cases x with
      | infty => exact ((infty_ne_coe a) h).elim
      | coe x => exact RingHom.mem_fieldRange.mpr ⟨x,coe_eq_coe.mp h⟩
    · intro h
      obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp h
      exact ⟨↑x,congrArg OnePoint.some hx⟩

theorem subline_support [Fintype F] (f : F →+* K) (g : GL (Fin 2) K) (p : OnePoint K) :
    g • p∈Sublines.subline f (Equiv.refl _) g ↔ overField f.fieldRange p := by
  classical
  rw [←map_overField]
  simp [Sublines.subline,(MulAction.injective g).eq_iff]

theorem embedded_size [Fintype F] (f : F →+* K) (g : GL (Fin 2) K) :
    (Sublines.subline f (Equiv.refl _) g).card = Nat.card F+1 := by
  classical
  have hi : Function.Injective (OnePoint.map (f : F → K)) := by
    intro x y
    cases x <;> cases y <;> simp [f.injective.eq_iff]
  have inj : Function.Injective (fun x : OnePoint F ↦ g • x.map f) := (MulAction.injective g).comp hi
  unfold Sublines.subline
  simp only [Equiv.refl_symm,Equiv.refl_apply]
  rw [card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card]
  exact Fintype.card_option

theorem subfield_support_eq {U : Finset (OnePoint K)} (S : Subfield K) [Fintype S]
    (g : GL (Fin 2) K) (mem : ∀ p : OnePoint K,g • p∈U ↔ overField S p) :
    U=Sublines.subline S.subtype (Equiv.refl _) g := by
  classical
  ext p
  obtain ⟨x,hx⟩ := (MulAction.toPerm g).surjective p
  change g • x=p at hx
  subst p
  rw [mem,subline_support]
  have same : S.subtype.fieldRange=S := by ext a;simp
  rw [same]

theorem line_order [Fintype K] [CharP K 2] {d : ℕ} (order : Nat.card K=2^d)
    {U : Finset (OnePoint K)} (hu : isSubfieldLine U) :
    ∃ e : ℕ, 0<e ∧ e ∣ d ∧ U.card=2^e+1 := by
  classical
  obtain ⟨S,g,h⟩ := hu
  let : Fintype S := Fintype.ofFinite S
  let : Algebra (ZMod 2) K := ZMod.algebra _ _
  let : Algebra (ZMod 2) S := ZMod.algebra _ _
  let e := Module.finrank (ZMod 2) S
  have dd : Module.finrank (ZMod 2) K=d := Nat.pow_right_injective (by decide : 1<2)
    ((FiniteField.pow_finrank_eq_natCard 2 K).trans order)
  have ed : e ∣ d := by
    rw [←dd]
    apply FiniteField.nonempty_algHom_iff_finrank_dvd.mp
    have eq : S.subtype.comp (algebraMap (ZMod 2) S)=algebraMap (ZMod 2) K := Subsingleton.elim _ _
    exact ⟨{ S.subtype with commutes' := RingHom.congr_fun eq }⟩
  refine ⟨e,Module.finrank_pos,ed,?_⟩
  rw [subfield_support_eq S g h,embedded_size,←FiniteField.pow_finrank_eq_natCard 2 S]

#print axioms map_overField
#print axioms embedded_size
#print axioms subfield_support_eq
#print axioms line_order
end Erdos722.TwoPunctures
