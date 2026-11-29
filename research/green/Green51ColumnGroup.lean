import Green51FourSpaceMasks
import Green51StabilizerChain

/-! # Additive permutations of the six-dimensional binary column space -/

open Finset Green50Downsets Green51FourSpace
namespace Green51ColumnGroup
abbrev Word := Fin 64
local notation "F" => ZMod 2
local notation "V" => Cube 6

def plus (x y : Word) : Word :=
  ⟨x.val ^^^ y.val,Nat.xor_lt_two_pow (n:=6) x.isLt y.isLt⟩

noncomputable abbrev vec : Word ≃ V := maskEquiv 6
theorem vec_plus (x y : Word) : vec (plus x y)=vec x+vec y := decode_xor 6 x.val y.val

def group (h : Word → ℕ) : Subgroup (Equiv.Perm Word) where
  carrier := {p | (∀ x,h (p x)=h x) ∧ ∀ x y,p (plus x y)=plus (p x) (p y)}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨hp,hp'⟩ ⟨hq,hq'⟩
    exact ⟨fun x => (hp (q x)).trans (hq x), fun x y => (congrArg p (hq' x y)).trans (hp' _ _)⟩
  inv_mem' := by
    rintro p ⟨hp,hp'⟩
    refine ⟨fun x => ?_,fun x y => ?_⟩
    · exact (hp (p.symm x)).symm.trans (congrArg h (p.apply_symm_apply x))
    · apply p.injective
      change p (p.symm (plus x y))=p (plus (p.symm x) (p.symm y))
      rw [p.apply_symm_apply,hp',p.apply_symm_apply,p.apply_symm_apply]

private noncomputable def linear {h : Word → ℕ} (p : group h) : V ≃ₗ[F] V := by
  let f := (vec.symm.trans p.val).trans vec
  have add (x y : V) : f (x+y)=f x+f y := by
    obtain ⟨s,rfl⟩ := vec.surjective x
    obtain ⟨t,rfl⟩ := vec.surjective y
    calc
      f (vec s+vec t)=vec (p.val (plus s t)) := by rw [←vec_plus];simp [f]
      _ = f (vec s)+f (vec t) := by rw [p.property.2,vec_plus];simp [f]
  have zero : f 0=0 := by simpa using (add 0 0).symm
  exact { f with
    map_add' := add
    map_smul' := fun r x => by
      change f (r • x)=r • f x
      rcases (show ∀ c : ZMod 2,c=0 ∨ c=1 by decide +kernel) r with rfl|rfl
      · simpa only [zero_smul] using zero
      · simp only [one_smul] }

private theorem linear_apply {h : Word → ℕ} (p : group h) (v : V) :
    linear p v=vec (p.val (vec.symm v)) := rfl

noncomputable def equivalence (h : Word → ℕ) :
    {u : V ≃ₗ[F] V // ∀ x,h (vec.symm (u (vec x)))=h x} ≃ group h where
  toFun u := ⟨(vec.trans u.val.toEquiv).trans vec.symm,u.property,fun x y => vec.injective (by simp [vec_plus])⟩
  invFun p := ⟨linear p,fun x => by simpa [linear_apply] using p.property.1 x⟩
  left_inv u := Subtype.ext (LinearEquiv.ext (fun x => by simp [linear_apply]))
  right_inv p := Subtype.ext (Equiv.ext (fun x => by simp [linear_apply]))

end Green51ColumnGroup
#print axioms Green51ColumnGroup.equivalence
