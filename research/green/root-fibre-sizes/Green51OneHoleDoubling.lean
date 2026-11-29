import Green51MaximumRootSize

/-! # Doubling a binary one-hole row by exchanging two labels -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs Green51HyperplaneRoots
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def swapZero (C : Finset V) (u : V) : Finset V := insert u (C.erase 0)

theorem swapped_card {C : Finset V} {u : V} (z : (0:V)∈C) (hole : C+C=univ.erase u) :
    (swapZero C u).card = C.card := by
  have absent : u ∉ C := by
    intro inside
    have v := add_mem_add z inside
    rw [zero_add,hole] at v
    exact notMem_erase _ _ v
  rw [swapZero,card_insert_of_notMem (fun hx => absent (mem_of_mem_erase hx))]
  exact card_erase_add_one z

theorem swapped_internal {C : Finset V} {u : V} (nz : u≠0) (hole : C+C=univ.erase u) :
    (C+C)∪(swapZero C u+swapZero C u)=univ.erase u := by
  rw [hole,union_eq_left]
  intro v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hv
  simp only [swapZero,mem_insert,mem_erase] at ha hb
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  · simpa only [ZModModule.add_self] using nz.symm
  · exact fun eq => hb.1 (add_left_cancel (eq.trans (add_zero _).symm))
  · exact fun eq => ha.1 (add_right_cancel (eq.trans (zero_add _).symm))
  · exact (mem_erase.mp (hole ▸ add_mem_add ha.2 hb.2)).1

theorem swapped_cross {C : Finset V} {u : V} (z : (0:V)∈C) (two : 1<C.card)
    (hole : C+C=univ.erase u) : C+swapZero C u=univ := by
  apply eq_univ_of_forall
  intro v
  have pair {a b : V} (ha : a∈C) (hb : b∈C) (ne : b≠0) :
      a+b∈C+swapZero C u :=
    add_mem_add ha (mem_insert_of_mem (mem_erase.mpr ⟨ne,hb⟩))
  by_cases vh : v=u
  · subst v
    simpa only [zero_add] using add_mem_add (s:=C) (t:=swapZero C u) z (mem_insert_self ..)
  by_cases zv : v=0
  · obtain ⟨b,hb,bn⟩ := exists_mem_ne two (0:V)
    simpa only [zv,ZModModule.add_self] using pair hb hb bn
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (hole ▸ (mem_erase.mpr ⟨vh,mem_univ _⟩ : v∈univ.erase u) : v∈C+C)
  by_cases bn : b=0
  · subst b
    rw [add_zero] at eq
    subst v
    simpa only [zero_add] using pair z ha zv
  · exact eq ▸ pair ha hb bn

theorem doubled_row {C : Finset V} {u : V} (nz : u≠0) (z : (0:V)∈C) (two : 1<C.card)
    (hole : C+C=univ.erase u) :
    let T := slab C (swapZero C u)
    T.card=2*C.card ∧ (0 : ZMod 2 × V)∈T ∧ T+T=univ.erase (0,u) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [root_card_sum,slab_rows,slab_rows,if_pos rfl,if_neg one_ne_zero,swapped_card z hole,two_mul]
  · change ((0:ZMod 2),(0:V))∈slab C (swapZero C u)
    simpa [slab,pack_mem] using z
  · ext ⟨w,v⟩
    rcases (show ∀ a:ZMod 2, a=0 ∨ a=1 by decide) w with rfl|rfl
    · rw [internal_slice]
      simp [slab_rows,swapped_internal nz hole]
    · rw [off_slice]
      simp [slab_rows,swapped_cross z two hole]

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.swapZero
#print axioms Green51PossibleRootFibres.swapped_card
#print axioms Green51PossibleRootFibres.swapped_internal
#print axioms Green51PossibleRootFibres.swapped_cross
#print axioms Green51PossibleRootFibres.doubled_row
