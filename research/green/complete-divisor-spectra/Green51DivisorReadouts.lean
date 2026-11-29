import Green51TypicalRootMultiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # All integer divisor readouts available to the roots of one modified square -/

open scoped Pointwise

namespace Green51FullDivisorSpectra

open Finset Green50Downsets Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs
open Green51NestedRootSizes Green51MultiplicativeRootSizes
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def readouts (k : ℕ) : Finset ℕ := k.divisors.image fun a => a+k/a

def AllSplits (B : Finset V) (u : V) : Prop := ∀ a b : ℕ, a*b=B.card → Split B u a b

theorem root_readouts_subset {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u) (pos : 0<B.card) :
    rootSizes B ⊆ readouts B.card := by
  intro s hs
  obtain ⟨A,sq,rfl⟩ := mem_rootSizes.mp hs
  let c := (rows A 0).card
  let d := (rows A 1).card
  have prod : c*d=B.card := root_card_product nz hole sq
  have cp : 0<c := by
    by_contra! no
    have z : c=0 := by omega
    rw [z,zero_mul] at prod
    omega
  have mem : c∈B.card.divisors := Nat.mem_divisors.mpr ⟨prod ▸ dvd_mul_right ..,pos.ne'⟩
  exact mem_image.mpr ⟨c,mem,by rw [←prod,Nat.mul_div_cancel_left _ cp]; exact (root_card_sum A).symm⟩

theorem realize_readouts {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    (pos : 0<B.card) (all : AllSplits B u) : rootSizes B=readouts B.card := by
  apply Subset.antisymm (root_readouts_subset nz hole pos)
  intro s hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  have pair := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  obtain ⟨A,sq,card,_,_⟩ := split_root nz hole (all a (B.card/a) pair)
  exact mem_rootSizes.mpr ⟨A,sq,card⟩

theorem divisor_menu {B : Finset V} {u : V} (all : AllSplits B u) : Menu B u B.card.divisors :=
  fun a ha => ⟨_,all a (B.card/a) (Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1)⟩

end Green51FullDivisorSpectra

#print axioms Green51FullDivisorSpectra.readouts
#print axioms Green51FullDivisorSpectra.AllSplits
#print axioms Green51FullDivisorSpectra.root_readouts_subset
#print axioms Green51FullDivisorSpectra.realize_readouts
#print axioms Green51FullDivisorSpectra.divisor_menu
