import Green39PeriodicKneserInput
import Green51DirectRootFibres

/-! # Maximum size for a prescribed nonempty odd row -/

open scoped Pointwise

open Finset Green51HyperplaneRoots Green51FibreGraphs Green51OneHoleRoots
open scoped Classical Pointwise

namespace Green51PeriodicRoots

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]

theorem period_add (B : Finset G) (live : B.Nonempty) :
    0 ∈ B.addStab ∧ B+B.addStab = B := by
  have zero : (0 : G) ∈ B.addStab := (mem_addStab live).mpr (zero_vadd _ _)
  refine ⟨zero,Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨b,hb,s,hs,rfl⟩ := mem_add.mp hz
    rw [add_comm,←vadd_eq_add]
    exact (mem_addStab live |>.mp hs) ▸ vadd_mem_vadd_finset (a := s) hb
  · intro b hb
    exact mem_add.mpr ⟨b,hb,0,zero,add_zero _⟩

theorem cross_upper {B : Finset G} (live : B.Nonempty) (A : Finset (ZMod 2 × G))
    (cross : rows A 0 + rows A 1 = B) : A.card ≤ B.card+B.addStab.card := by
  have kn := add_kneser (rows A 0) (rows A 1)
  rw [cross] at kn
  have inc (S : Finset G) : S ⊆ S+B.addStab := fun x hx =>
    mem_add.mpr ⟨x,hx,0,(period_add B live).1,add_zero x⟩
  rw [root_card_sum]
  exact (Nat.add_le_add (card_le_card (inc _)) (card_le_card (inc _))).trans kn

theorem slab_upper {B : Finset G} (live : B.Nonempty) (A : Finset (ZMod 2 × G))
    (eq : A+A = slab univ B) : A.card ≤ B.card+B.addStab.card :=
  cross_upper live A ((root_equations B A).mp eq).1

theorem maximum_with_odd_row (B : Finset G) (live : B.Nonempty) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod 2 × G),rows (A+A) 1 = B ∧ A.card=k}
      (B.card+B.addStab.card) := by
  have key (A : Finset (ZMod 2 × G)) : rows (A+A) 1 = rows A 0 + rows A 1 := by
    ext v
    simpa only [rows,mem_filter,mem_univ,true_and] using off_slice A v
  let A := slab B B.addStab
  refine ⟨⟨A,?_,by rw [root_card_sum];simp [A,slab_rows]⟩,?_⟩
  · simpa [key,A,slab_rows] using (period_add B live).2
  · rintro k ⟨S,eq,rfl⟩
    exact cross_upper live S ((key S).symm.trans eq)

theorem slab_maximum (B : Finset G) (live : B.Nonempty) (full : B+B = univ) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod 2 × G),A+A=slab univ B ∧ A.card=k}
      (B.card+B.addStab.card) := by
  let A := slab B B.addStab
  have cross := (period_add B live).2
  have good : A+A=slab univ B := by
    apply (root_equations B A).mpr
    simpa [A,slab_rows,full] using And.intro cross (show (B+B) ∪ (B.addStab+B.addStab)=univ by simp [full])
  refine ⟨⟨A,good,by rw [root_card_sum];simp [A,slab_rows]⟩,?_⟩
  rintro k ⟨W,hit,rfl⟩
  exact slab_upper live W hit

end Green51PeriodicRoots

#print axioms Green51PeriodicRoots.period_add
#print axioms Green51PeriodicRoots.cross_upper
#print axioms Green51PeriodicRoots.slab_upper
#print axioms Green51PeriodicRoots.maximum_with_odd_row
#print axioms Green51PeriodicRoots.slab_maximum
