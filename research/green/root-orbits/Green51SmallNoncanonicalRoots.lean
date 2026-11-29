import Green51MaximumRootOrbit
import Green51ComplementaryFibrePairs

/-! # Any other root has two fibres of size at least four and is at most a quarter of the row size plus four -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem small_root_bound {c d : ℕ} (hc : 4≤c) (hd : 4≤d) : c+d≤c*d/4+4 := by
  have expand : 4*(c+d)≤c*d+16 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hd
    subst_vars
    nlinarith
  omega

theorem alternative_size {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) (other : A∉largest_roots B) :
    4≤(rows A 0).card ∧ 4≤(rows A 1).card ∧ A.card≤B.card/4+4 := by
  obtain ⟨cross,cover⟩ := root_rows B u hu only A root
  have sz := root_card_product hu only root
  have pos := card_pos.mpr (row_nonempty hu only)
  rw [←sz] at pos
  have p₀ : 0<(rows A 0).card := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
  have p₁ : 0<(rows A 1).card := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
  have notone : ¬((rows A 0).card=1 ∨ (rows A 1).card=1) := by
    intro h
    exact other (mem_filter.mpr ⟨mem_univ _,root,(maximum_iff_singleton hu only root).2.mpr h⟩)
  have c := fibre_size_gap cross cover only (by omega)
  have d := fibre_size_gap (by rw [add_comm,cross] : rows A 1+rows A 0=B)
    (by rw [union_comm,cover]) only (by omega)
  exact ⟨c,d,by rw [root_card_sum,←sz]; exact small_root_bound c d⟩

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.small_root_bound
#print axioms Green51OneHoleRoots.alternative_size
