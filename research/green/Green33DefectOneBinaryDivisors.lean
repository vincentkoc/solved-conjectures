import Green33DefectOneDyadicQuotients
import Green33DefectOneCharacterObstructions
import Green33EvenOrderQuotientSize

/-! The octic obstruction bounds the two-part by sixteen. A two-part
of sixteen forces four elements of two-torsion and a quartic character. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33TorsionDeficit Green33ReflectionRigidity
private def fold8:ZMod 16→+ZMod 8:=(ZMod.castHom (by decide:8∣16) (ZMod 8)).toAddMonoidHom

private theorem fold_zero:∀ y:ZMod 16,y+y=0 → fold8 y=0:=by decide +kernel

open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem binary_restriction (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1) (large:7≤D.card):
    (¬32∣Fintype.card G) ∧ (16∣Fintype.card G → ∃ v:ℤ,v^2=D.card ∨ v^2=(D.card:ℤ)+2):=by
  have bin:=binary_size D stable full size odd
  have kind:=(one_surplus_profile D stable full odd size).1
  have choice:(twoTorsion G).card=2 ∨ (twoTorsion G).card=4:=by omega
  have four (dv:16∣Fintype.card G):(twoTorsion G).card=4:=by
    rcases choice with two|four
    · obtain ⟨p,sur⟩:=dyadic_quotient 2 4 3 two.le dv (by decide)
      have f:Function.Surjective fold8:=ZMod.castHom_surjective (by decide:8∣16)
      have kill (x:G) (h:x+x=0):fold8 (p x)=0:=fold_zero (p x) (by rw [←map_add,h,map_zero])
      obtain ⟨P⟩:=character_profile D stable full odd size (fold8.comp p) (f.comp sur) (Or.inr kill)
      exact (octic_exclusion _ large odd P).elim
    exact four
  constructor
  · intro dv
    have t:=four ((by decide:16∣32).trans dv)
    obtain ⟨p,sur⟩:=dyadic_quotient 4 5 2 t.le dv (by decide)
    obtain ⟨P⟩:=character_profile D stable full odd size p sur (Or.inl t)
    exact octic_exclusion _ large odd P
  intro dv
  have t:=four dv
  obtain ⟨p,sur⟩:=dyadic_quotient 4 4 1 t.le dv (by decide)
  obtain ⟨P⟩:=character_profile D stable full odd size p sur (Or.inl t)
  exact quartic_square _ P

#print axioms binary_restriction
end
end Green33FiniteDefectOne
