import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! # Counting permutations over a fixed permutation of column types -/
namespace Green51ColumnFibres
variable {P C : Type*} (a : P → C) (r : Equiv.Perm C)
abbrev Fibre (c : C) := {x : P // a x=c}

private def restrict (s : Equiv.Perm P) (h : ∀ x, a (s x)=r (a x)) (c : C) :
    Fibre a c ≃ Fibre a (r c) where
  toFun x := ⟨s x.val,(h _).trans (congrArg r x.property)⟩
  invFun y := ⟨s.symm y.val,r.injective (by rw [←h,s.apply_symm_apply];exact y.property)⟩
  left_inv x := Subtype.ext (s.symm_apply_apply _)
  right_inv y := Subtype.ext (s.apply_symm_apply _)

private def liftFun (e : ∀ c,Fibre a c ≃ Fibre a (r c)) (x : P) : P := (e (a x) ⟨x,rfl⟩).val

private theorem lift_on (e : ∀ c,Fibre a c ≃ Fibre a (r c)) {c : C} (x : Fibre a c) :
    liftFun a r e x.val=(e c x).val := by
  rcases x with ⟨x,rfl⟩
  rfl

private theorem lift_type (e : ∀ c,Fibre a c ≃ Fibre a (r c)) (x : P) :
    a (liftFun a r e x)=r (a x) := (e (a x) ⟨x,rfl⟩).property

private theorem lift_injective (e : ∀ c,Fibre a c ≃ Fibre a (r c)) :
    Function.Injective (liftFun a r e) := by
  intro x y h
  have same := r.injective (((lift_type a r e x).symm.trans (congrArg a h)).trans (lift_type a r e y))
  let y' : Fibre a (a x) := ⟨y,same.symm⟩
  have eq : e (a x) ⟨x,rfl⟩=e (a x) y' := Subtype.ext (h.trans (lift_on a r e y'))
  exact congrArg Subtype.val ((e _).injective eq)

variable [Fintype P]

noncomputable def lifts :
    {s : Equiv.Perm P // ∀ x, a (s x)=r (a x)} ≃ (∀ c,Fibre a c ≃ Fibre a (r c)) where
  toFun s := restrict a r s.val s.property
  invFun e := ⟨Equiv.ofBijective _ ⟨lift_injective a r e, Finite.surjective_of_injective (lift_injective a r e)⟩,
    lift_type a r e⟩
  left_inv _ := Subtype.ext (Equiv.ext (fun _ => rfl))
  right_inv e := funext (fun _ => Equiv.ext (fun x => Subtype.ext (lift_on a r e x)))

theorem count [Fintype C] [DecidableEq C] (h : ∀ c,Fintype.card (Fibre a c)=Fintype.card (Fibre a (r c))) :
    Nat.card {s : Equiv.Perm P // ∀ x, a (s x)=r (a x)} = ∏ c,(Fintype.card (Fibre a c)).factorial := by
  classical
  rw [Nat.card_congr (lifts a r),Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun c _ => Fintype.card_equiv (Fintype.equivOfCardEq (h c)))

end Green51ColumnFibres
#print axioms Green51ColumnFibres.count
