import Mathlib

/-! # Binary digit collisions for the weights one, two and three -/

namespace Green16BinaryDigitCollisions

abbrev Word (n : ℕ) := Fin n → ZMod 2

def diff {n : ℕ} (a b : Word n) : Fin n → ℤ := fun i => (b i).val-(a i).val

def weighted {n : ℕ} (x y z : Word n) : Fin n → ℕ :=
  fun i => (x i).val+2*(y i).val+3*(z i).val

theorem coordinate (x y z u v w : ZMod 2) :
    x.val+2*y.val+3*z.val=u.val+2*v.val+3*w.val ↔
      (u.val:ℤ)-x.val=(v.val:ℤ)-y.val ∧ (u.val:ℤ)-x.val=(z.val:ℤ)-w.val := by
  have ax := x.val_lt
  have ay := y.val_lt
  have az := z.val_lt
  have au := u.val_lt
  have av := v.val_lt
  have aw := w.val_lt
  constructor
  · intro eq
    have hx : x.val=0 ∨ x.val=1 := by omega
    have hy : y.val=0 ∨ y.val=1 := by omega
    have hz : z.val=0 ∨ z.val=1 := by omega
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;> omega
  · omega

theorem collision {n : ℕ} (x y z u v w : Word n) :
    weighted x y z=weighted u v w ↔ diff x u=diff y v ∧ diff x u=diff w z := by
  constructor
  · intro h
    have eq (i : Fin n) := (coordinate ..).mp (congrFun h i)
    exact ⟨funext (fun i => (eq i).1),funext (fun i => (eq i).2)⟩
  · rintro ⟨h,k⟩
    exact funext fun i => (coordinate ..).mpr ⟨congrFun h i,congrFun k i⟩

theorem zero_iff {n : ℕ} (a b : Word n) : diff a b=0 ↔ a=b := by
  constructor
  · intro h
    funext i
    apply ZMod.val_injective
    have e := congrFun h i
    change (b i).val-(a i).val= (0:ℤ) at e
    omega
  · rintro rfl
    ext
    simp [diff]

theorem translate_unique {n : ℕ} {a b c : Word n} (eq : diff a b=diff a c) : b=c := by
  funext i
  apply ZMod.val_injective
  have h := congrFun eq i
  change ((b i).val:ℤ)-(a i).val=(c i).val-(a i).val at h
  omega

end Green16BinaryDigitCollisions

#print axioms Green16BinaryDigitCollisions.collision
