import Green51SumsetFibres

/-! # Root fibres at a linear hyperplane -/

open scoped Pointwise

namespace Green51HyperplaneRoots
open Finset Green51FibreGraphs
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]

theorem cross_absorbs_internal (P Q : Finset G) (hq : Q.Nonempty) :
    P + P ⊆ (P + Q) + (P + Q) := by
  obtain ⟨z,hz⟩ := hq
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
  exact mem_add.mpr ⟨x+z, add_mem_add hx hz, y+z, add_mem_add hy hz, by
    rw [add_add_add_comm, ZModModule.add_self, add_zero]⟩

theorem two_fibre_test (B : Finset G) :
    (∃ P Q : Finset G, P + Q = B ∧ (P + P) ∪ (Q + Q) = univ) ↔
      B = ∅ ∨ B + B = univ := by
  classical
  constructor
  · rintro ⟨P,Q,cross,full⟩
    subst B
    by_cases empty : P + Q = ∅
    · exact Or.inl empty
    right
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨x,hx,y,hy,_⟩ := mem_add.mp ht
    apply eq_univ_of_forall
    intro v
    have inside : v ∈ (P+P) ∪ (Q+Q) := full.symm ▸ mem_univ v
    rcases mem_union.mp inside with h|h
    · exact cross_absorbs_internal P Q ⟨y,hy⟩ h
    · simpa only [add_comm Q P] using cross_absorbs_internal Q P ⟨x,hx⟩ h
  · rintro (rfl|full)
    · refine ⟨univ, ∅, by simp, ?_⟩
      apply eq_univ_of_forall
      intro z
      exact mem_union_left _ (mem_add.mpr ⟨z, mem_univ _, 0, mem_univ _, add_zero _⟩)
    · refine ⟨B, {0}, by rw [show ({0} : Finset G) = 0 from rfl, add_zero], ?_⟩
      exact eq_univ_of_forall fun z => mem_union_left _ (full.symm ▸ mem_univ z)

theorem off_slice (A : Finset (ZMod 2 × G)) (v : G) :
    (1,v) ∈ A+A ↔ v ∈ rows A 0 + rows A 1 := by
  constructor
  · intro h
    obtain ⟨⟨a,x⟩, hx, ⟨b,y⟩, hy, eq⟩ := mem_add.mp h
    have bits : a+b=1 := congrArg Prod.fst eq
    have sum : x+y=v := congrArg Prod.snd eq
    have cases (z : ZMod 2) : z=0 ∨ z=1 := by decide +revert
    rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl
    · norm_num at bits
    · exact mem_add.mpr ⟨x, by simpa [rows] using hx, y, by simpa [rows] using hy, sum⟩
    · exact mem_add.mpr ⟨y, by simpa [rows] using hy, x, by simpa [rows] using hx, (add_comm _ _).trans sum⟩
    · exact False.elim ((by decide : (1 : ZMod 2) + 1 ≠ 1) bits)
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    exact mem_add.mpr ⟨(0,x), by simpa [rows] using hx, (1,y), by simpa [rows] using hy, Prod.ext (zero_add _) rfl⟩

end Green51HyperplaneRoots

#print axioms Green51HyperplaneRoots.cross_absorbs_internal
#print axioms Green51HyperplaneRoots.two_fibre_test
#print axioms Green51HyperplaneRoots.off_slice
