import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Counting fixed characteristic-zero roots once their distinct reductions
are known. The p-power-fixed residue elements form exactly the prime field. -/
namespace Erdos478.ReducedProgressions
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]

def primeCast (p : ℕ) (F : Type*) [Field F] [CharP F p] : ZMod p →+* F :=
  ZMod.castHom (dvd_refl p) F

theorem in_prime_image (x : F) :
    (∃ a : ZMod p,primeCast p F a=x) ↔ x^p=x := by
  rw [←Subfield.mem_bot_iff_pow_eq_self F p,←ZMod.fieldRange_castHom_eq_bot p]
  rfl

/-- A root above the prime field is fixed precisely when its unique reduction
lies in the prime field. No complete-splitting assumption modulo p is needed. -/
theorem fixed_residue_card {Y : Type*} (reduce : Y → F) (inj : Function.Injective reduce)
    (move : Y → Y) (frob : ∀ y,reduce (move y)=(reduce y)^p)
    (P : ZMod p → Prop) (roots : ∀ a,P a ↔ ∃ y, reduce y=primeCast p F a) :
    Nat.card {y // move y=y}=Nat.card {a // P a} := by
  let U := {y // move y=y}
  have lifts (u : U) : ∃ a : ZMod p,primeCast p F a=reduce u.val := by
    apply (in_prime_image _).mpr
    rw [←frob,u.property]
  let f (u : U) : {a // P a} :=
    ⟨Classical.choose (lifts u),(roots _).mpr ⟨u.val,(Classical.choose_spec (lifts u)).symm⟩⟩
  have spec (u : U) : primeCast p F (f u).val=reduce u.val := Classical.choose_spec (lifts u)
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro u v eq
    apply Subtype.ext
    apply inj
    rw [←spec,←spec,eq]
  · intro a
    obtain ⟨y,hy⟩ := (roots a.val).mp a.property
    have poweq := (in_prime_image (reduce y)).mp ⟨a.val,hy.symm⟩
    let u : U := ⟨y,inj ((frob y).trans poweq)⟩
    refine ⟨u,Subtype.ext ((primeCast p F).injective ?_)⟩
    exact (spec u).trans hy

#print axioms in_prime_image
#print axioms fixed_residue_card
end
end Erdos478.ReducedProgressions
