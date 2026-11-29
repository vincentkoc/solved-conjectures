import Mathlib

/-! # Mixed factorial products on the four signed inversion slots -/
namespace Erdos478.SignedProducts
open Finset

abbrev Slot := Bool × Bool
abbrev Shape := (Bool × Bool) × (Bool × Bool)
abbrev Code := Bool × Bool × Bool

def pick (m : Bool × Bool) (neg : Bool) : Bool := if neg then m.2 else m.1

/-- A slot records negation and inversion. The even set is invariant under their composite. -/
def evenAt (s : Shape) (t : Slot) := pick s.1 (t.1 ^^ t.2)
def oddAt (s : Shape) (t : Slot) := pick s.2 t.1

def occupied (s : Shape) := (univ : Finset Slot).filter fun t => evenAt s t || oddAt s t

inductive Kind | empty | even | odd | mixed | full
  deriving DecidableEq

instance : Fintype Kind := ⟨{.empty,.even,.odd,.mixed,.full}, by intro k; cases k <;> decide⟩

def kind (s : Shape) := match (occupied s).card with
  | 0 => Kind.empty
  | 2 => if s.1.1 || s.1.2 then Kind.even else Kind.odd
  | 3 => Kind.mixed
  | _ => Kind.full

def weight : Kind → ℕ | .empty => 0 | .even | .odd => 2 | .mixed => 3 | .full => 4

def code (s t : Slot) : Code := (s.2,t.2,s.1 ^^ t.1)

def codes (s t : Shape) := ((univ : Finset (Slot × Slot)).filter (fun z =>
  (evenAt s z.1 && oddAt t z.2) || (oddAt s z.1 && evenAt t z.2))).image (fun z => code z.1 z.2)

def capacity : Kind → Kind → ℕ
  | .empty,_ | _,.empty | .even,.even | .odd,.odd => 0
  | .full,_ | _,.full => 8
  | .mixed,.mixed => 6
  | _,_ => 4

theorem slot_count : ∀ s : Shape,(occupied s).card=weight (kind s) := by decide +kernel

theorem code_count : ∀ s t : Shape,(codes s t).card ≤ capacity (kind s) (kind t) := by decide +kernel

/-- One representative of each type attains every entry of the upper table. -/
def representative : Kind → Shape
  | .empty => ((false,false),(false,false))
  | .even => ((true,false),(false,false))
  | .odd => ((false,false),(true,false))
  | .mixed => ((true,false),(true,false))
  | .full => ((true,true),(true,true))

theorem capacity_attained : ∀ i j : Kind, kind (representative i) = i ∧
    (codes (representative i) (representative j)).card = capacity i j := by decide +kernel

theorem capacity_identity (e o m f : ℤ) :
    3*(2*e+2*o+3*m+4*f)^2-8*(4*e*o+4*m*(e+o)+8*f*(e+o)+3*m^2+8*m*f+4*f^2)=
      4*(e+o-2*f)^2+8*(e-o)^2+3*m^2+4*m*(e+o+2*f) := by ring

#print axioms slot_count
#print axioms code_count
#print axioms capacity_attained
#print axioms capacity_identity
end Erdos478.SignedProducts
