import Green53MaskDirectionEnumeration

/-! # A finite positive operator for retained and erased columns -/

open scoped Pointwise

open Green53ErasedGeometry
open scoped Classical BigOperators
namespace Green53MaskSpectrum

variable {V : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]

def rank_step (N : ℕ) (keep : Bool) (g : ℕ→ℕ) (m : ℕ) :=
  m*g m + if keep then 0 else (N-m)*g (2*m)

theorem column_weight (D : Set V) (keep : Bool) (g : ℕ→ℕ) :
    (∑ b : column_choices D keep, if b.val∈D then g (Nat.card D) else g (2*Nat.card D)) =
      rank_step (Nat.card V) keep g (Nat.card D) := by
  classical
  cases keep with
  | true =>
    let e : column_choices D true ≃ D :=
      { toFun := fun b => ⟨b.val,b.property rfl⟩
        invFun := fun b => ⟨b.val,fun _ => b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h (b : column_choices D true) : b.val∈D := b.property rfl
    simp only [h,if_true,Finset.sum_const,Finset.card_univ,smul_eq_mul,rank_step,add_zero]
    rw [←Nat.card_eq_fintype_card,Nat.card_congr e]
  | false =>
    let e : column_choices D false ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v,by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have sum := e.sum_comp (fun v : V => if v∈D then g (Nat.card D) else g (2*Nat.card D))
    change (∑ b : column_choices D false, if e b∈D then _ else _) = _
    rw [sum,Finset.sum_ite]
    have inside : Finset.univ.filter (fun v => v∈D)=D.toFinset := by ext;simp
    have outside : Finset.univ.filter (fun v => v∉D)=Dᶜ.toFinset := by ext;simp
    rw [inside,outside]
    simp only [Finset.sum_const,smul_eq_mul,Set.toFinset_card,rank_step,Bool.false_eq_true,if_false]
    rw [Fintype.card_compl_set]
    simp only [Nat.card_eq_fintype_card]

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.rank_step
#print axioms Green53MaskSpectrum.column_weight
