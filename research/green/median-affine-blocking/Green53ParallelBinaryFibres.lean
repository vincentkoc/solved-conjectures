import Green53CovectorTransport

/-! # Exchanging one coordinate of a binary quotient -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def exchange (Q : V →ₗ[F] W) (d : W) (l : V →ₗ[F] F) (a : W →ₗ[F] F) :
    V →ₗ[F] W := Q+(l-a.comp Q).smulRight d

theorem exchange_apply (Q : V →ₗ[F] W) (d : W) (l : V →ₗ[F] F) (a : W →ₗ[F] F) (x : V) :
    exchange Q d l a x=Q x+(l x-a (Q x)) • d := rfl

theorem exchange_surjective (Q : V →ₗ[F] W) (surj : Function.Surjective Q) (d : W)
    (l : V →ₗ[F] F) (a : W →ₗ[F] F) (v : V) (ker : Q v=0) (unit : l v=1) :
    Function.Surjective (exchange Q d l a) := by
  intro y
  obtain ⟨x,rfl⟩ := surj y
  let z := x+(a (Q x)-l x) • v
  have qz : Q z=Q x := by simp [z,ker]
  have lz : l z=a (Q x) := by simp [z,unit,smul_eq_mul]
  exact ⟨z,by simp [exchange_apply,qz,lz]⟩

theorem exchange_pair (Q : V →ₗ[F] W) (d : W) (l : V →ₗ[F] F) (a : W →ₗ[F] F) {x p : V}
    (bit : a d=1) (row : Q x=Q p+d) (same : l x=l p) :
    exchange Q d l a x=exchange Q d l a p := by
  simp only [exchange_apply,row,same,map_add,bit]
  rw [sub_add_eq_sub_sub,sub_smul,one_smul]
  abel

theorem exchange_other (Q : V →ₗ[F] W) (d : W) (l : V →ₗ[F] F) (a : W →ₗ[F] F) {x p : V}
    (hit : exchange Q d l a x=exchange Q d l a p+d) : Q x=Q p ∨ Q x=Q p+d := by
  let b := (l p-a (Q p))+1-(l x-a (Q x))
  have eqn : Q x=Q p+b • d := by
    apply add_right_cancel (b:=(l x-a (Q x)) • d)
    calc
      _ = Q p+(l p-a (Q p)) • d+d := hit
      _ = Q p+b • d+(l x-a (Q x)) • d := by dsimp [b]; simp only [sub_smul,add_smul,one_smul]; abel
  rcases (show ∀ v:F,v=0 ∨ v=1 from by decide) b with h|h
  · exact Or.inl (by simpa [h] using eqn)
  · exact Or.inr (by simpa [h] using eqn)

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.exchange
#print axioms Green53MedianAffineBlocking.exchange_apply
#print axioms Green53MedianAffineBlocking.exchange_surjective
#print axioms Green53MedianAffineBlocking.exchange_pair
#print axioms Green53MedianAffineBlocking.exchange_other
