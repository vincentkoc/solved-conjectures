import Green51DirectRootFibres

/-! # Every pair in a nontrivial root fibre extends to four distinct labels summing to the hole -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem same_side_partner {C D B : Finset V} {u z : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u)
    (nz : z≠0) (hit : z∈C+C) : z+u∈C+C := by
  have ne : z+u≠u := fun eq => nz (add_right_cancel (eq.trans (zero_add u).symm))
  have h : z+u∈(C+C)∪(D+D) := cover ▸ mem_erase.mpr ⟨ne,mem_univ _⟩
  exact (mem_union.mp h).resolve_right fun opp =>
    opposite_excluded cross only hit opp (by rw [←add_assoc,ZModModule.add_self,zero_add])

theorem four_point_completion {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u)
    {a b : V} (ha : a∈C) (hb : b∈C) (ab : a≠b) :
    ∃ c∈C, ∃ d∈C, c≠d ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ a+b+(c+d)=u := by
  have forbid {x y : V} (hx : x∈C) (hy : y∈C) : x+y≠u := by
    have h := mem_union_left (D+D) (add_mem_add hx hy)
    rw [cover] at h
    exact (mem_erase.mp h).1
  have nz : a+b≠0 := fun eq => ab (add_right_cancel (eq.trans (ZModModule.add_self b).symm))
  obtain ⟨c,hc,d,hd,eq⟩ := mem_add.mp (same_side_partner cross cover only nz (add_mem_add ha hb))
  have total : a+b+(c+d)=u := by rw [eq,←add_assoc,ZModModule.add_self,zero_add]
  have repeated (v w x : V) : v+w+(v+x)=w+x := by rw [add_add_add_comm,ZModModule.add_self,zero_add]
  refine ⟨c,hc,d,hd,?_,?_,?_,?_,?_,total⟩
  · rintro rfl
    exact forbid ha hb (by simpa only [ZModModule.add_self,add_zero] using total)
  · rintro rfl
    exact forbid hb hd ((repeated _ _ _).symm.trans total)
  · rintro rfl
    rw [add_comm c a] at total
    exact forbid hb hc ((repeated _ _ _).symm.trans total)
  · rintro rfl
    rw [add_comm a b] at total
    exact forbid ha hd ((repeated _ _ _).symm.trans total)
  · rintro rfl
    rw [add_comm a b,add_comm c b] at total
    exact forbid ha hc ((repeated _ _ _).symm.trans total)

theorem fibre_size_gap {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) (many : 1<C.card) : 4≤C.card := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
  obtain ⟨c,hc,d,hd,cd,ac,ad,bc,bd,_⟩ := four_point_completion cross cover only ha hb ab
  have inc : ({a,b,c,d} : Finset V) ⊆ C := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha ⟨hb,hc,hd⟩
  simpa [ab,ac,ad,bc,bd,cd] using card_le_card inc

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.same_side_partner
#print axioms Green51OneHoleRoots.four_point_completion
#print axioms Green51OneHoleRoots.fibre_size_gap
