import Green53OneMissingValue

/-! # The triangular extension preserves equal cardinality of every labelled fibre -/

open scoped Pointwise

namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def uniform_fibres (f : U → V) : Prop := ∀ y, Nat.card {x // f x=y} * Nat.card V = Nat.card U

def selector_zero_fibre (f : U → V) (y : V) :
    {p // selector_map f p=(0,y)} ≃ V × {x // f x=y} where
  toFun p := (p.val.2.1,⟨p.val.2.2,by
    have a : p.val.1=0 := congrArg Prod.fst p.property
    simpa [selector_map,a] using congrArg Prod.snd p.property⟩)
  invFun p := ⟨(0,p.1,p.2.val),by simp [selector_map,p.2.property]⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst p.property).symm rfl
  right_inv p := rfl

def selector_one_fibre (f : U → V) (y : V) : {p // selector_map f p=(1,y)} ≃ U where
  toFun p := p.val.2.2
  invFun x := ⟨(1,y-f x,x),by simp [selector_map]⟩
  left_inv p := by
    apply Subtype.ext
    have a : p.val.1=1 := congrArg Prod.fst p.property
    have e : f p.val.2.2+p.val.2.1=y := by
      simpa [selector_map,a] using congrArg Prod.snd p.property
    have t : y-f p.val.2.2=p.val.2.1 := sub_eq_iff_eq_add.mpr (e.symm.trans (add_comm _ _))
    exact Prod.ext a.symm (Prod.ext t rfl)
  right_inv _ := rfl

theorem selector_uniform (f : U → V) (bal : uniform_fibres f) : uniform_fibres (selector_map f) := by
  rintro ⟨a,y⟩
  rcases (show ∀ c : F, c=0 ∨ c=1 from by decide) a with rfl | rfl
  · rw [Nat.card_congr (selector_zero_fibre f y),Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod]
    have eq' := bal y
    nlinarith [congrArg (fun z => Nat.card F * Nat.card V * z) eq']
  · rw [Nat.card_congr (selector_one_fibre f y),Nat.card_prod,Nat.card_prod,Nat.card_prod]
    ring

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.uniform_fibres
#print axioms Green53QuadraticProfiles.selector_zero_fibre
#print axioms Green53QuadraticProfiles.selector_one_fibre
#print axioms Green53QuadraticProfiles.selector_uniform
