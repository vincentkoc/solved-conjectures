import Green51PairedExceptionCounts

/-! # The two square fibres of a root when a binary sumset misses one internal direction -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem modified_rows (B : Finset V) (u : V) (hu : u≠0) (only : B+B=univ.erase u) :
    modified B=slab (univ.erase u) B := by
  change slab {0} B+slab {0} B=_
  rw [split_square,only,insert_eq_of_mem (mem_erase.mpr ⟨Ne.symm hu,mem_univ _⟩)]

theorem root_rows (B : Finset V) (u : V) (hu : u≠0) (only : B+B=univ.erase u)
    (A : Finset (ZMod 2 × V)) (root : A+A=modified B) :
    rows A 0+rows A 1=B ∧ (rows A 0+rows A 0)∪(rows A 1+rows A 1)=univ.erase u := by
  rw [modified_rows B u hu only] at root
  constructor
  · ext z
    rw [←off_slice,root]
    simp [slab,pack_mem]
  · ext z
    rw [←internal_slice,root]
    simp [slab,pack_mem]

theorem opposite_excluded {C D B : Finset V} {u : V} (cross : C+D=B)
    (only : B+B=univ.erase u) {x y : V} (hx : x∈C+C) (hy : y∈D+D) : x+y≠u := by
  intro eq
  have h := add_mem_add hx hy
  rw [add_add_add_comm,cross,only,eq] at h
  exact (notMem_erase _ _) h

theorem separated_squares {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u)
    {z : V} (hc : z∈C+C) (hd : z∈D+D) : z=0 := by
  by_contra nz
  have ne : z+u≠u := fun eq => nz (add_right_cancel (eq.trans (zero_add u).symm))
  have h : z+u∈(C+C)∪(D+D) := cover ▸ mem_erase.mpr ⟨ne,mem_univ _⟩
  rcases mem_union.mp h with x|x
  · exact opposite_excluded cross only x hd (by rw [add_right_comm,ZModModule.add_self,zero_add])
  · exact opposite_excluded cross only hc x (by rw [←add_assoc,ZModModule.add_self,zero_add])

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.modified_rows
#print axioms Green51OneHoleRoots.root_rows
#print axioms Green51OneHoleRoots.opposite_excluded
#print axioms Green51OneHoleRoots.separated_squares
