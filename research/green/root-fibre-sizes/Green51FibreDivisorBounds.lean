import Green51RequiredFibreSizes
import Green51FibreWitnessTransport
import Green51MaximumRootSize

/-! # Divisibility bounds on the cardinality of a nonmaximum root -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green51BoundaryPairs Green51OneHoleRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def Allowed (c : ℕ) : Prop := c=4 ∨ c=8 ∨ 10≤c

theorem root_factors {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) (smaller : A.card<B.card+1) :
    Allowed (rows A 0).card ∧ Allowed (rows A 1).card := by
  obtain ⟨cross,cover⟩ := root_rows B u nz hole A root
  have pr := root_card_product nz hole root
  have pos := card_pos.mpr (row_nonempty nz hole)
  have one := (maximum_iff_singleton nz hole root).2
  have neither := mt one.mpr smaller.ne
  have p : 0<(rows A 0).card*(rows A 1).card := pr ▸ pos
  have left : 0<(rows A 0).card := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
  have right : 0<(rows A 1).card := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
  push_neg at neither
  refine ⟨admissible_size cross cover hole (by omega),admissible_size (D:=rows A 0) ?_ ?_ hole (by omega)⟩
  · exact (add_comm _ _).trans cross
  · exact (union_comm _ _).trans cover

theorem root_cap {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) (smaller : A.card<B.card+1) {r : ℕ}
    (floor : ∀ c, c∣B.card → Allowed c → r≤c) : r*A.card≤B.card+r^2 := by
  obtain ⟨x,y⟩ := root_factors nz hole root smaller
  have pair := root_card_product nz hole root
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (floor _ ⟨_,pair.symm⟩ x)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (floor _ ⟨_,(mul_comm ..).trans pair |>.symm⟩ y)
  rw [root_card_sum,←pair,ha,hb]
  nlinarith

theorem odd_cap {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) (smaller : A.card<B.card+1)
    (odd : ¬2∣B.card) : 11*A.card≤B.card+121 := by
  apply root_cap nz hole root smaller (r:=11)
  intro c dvd h
  have n : ¬2∣c := fun bad => odd (bad.trans dvd)
  rcases h with rfl|rfl|h <;> omega

theorem nonmultiple_four_cap {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) (smaller : A.card<B.card+1)
    (indiv : ¬4∣B.card) : 10*A.card≤B.card+100 := by
  apply root_cap nz hole root smaller (r:=10)
  intro c dvd h
  have n : ¬4∣c := fun bad => indiv (bad.trans dvd)
  rcases h with rfl|rfl|h <;> omega

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.Allowed
#print axioms Green51PossibleRootFibres.root_factors
#print axioms Green51PossibleRootFibres.root_cap
#print axioms Green51PossibleRootFibres.odd_cap
#print axioms Green51PossibleRootFibres.nonmultiple_four_cap
