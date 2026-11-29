import Green51ComplementaryFibrePairs

/-! # Excluding five-point fibres by the unique complement of a four-point sum -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51OneHoleRoots Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem quad_complement {C Q : Finset V} (size : C.card=5) (four : Q.card=4) (sub : Q⊆C) {u : V}
    (total : Q.sum id=u) : C.sum id+u∈C ∧ C.sum id+u∉Q := by
  have card : (C\Q).card=1 := by rw [card_sdiff_of_subset sub,size,four]
  obtain ⟨z,eq⟩ := card_eq_one.mp card
  have hz : z∈C\Q := eq ▸ mem_singleton_self z
  have sums := sum_sdiff (f:=id) sub
  rw [eq,sum_singleton,total] at sums
  change z+u=C.sum id at sums
  rw [←sums,add_assoc,ZModModule.add_self,add_zero]
  exact mem_sdiff.mp hz

theorem five_impossible {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) : C.card≠5 := by
  intro size
  have point (x : V) (hx : x∈C) : C.sum id+u∈C ∧ C.sum id+u≠x := by
    obtain ⟨y,hy,yx⟩ := exists_mem_ne (show 1< C.card by omega) x
    obtain ⟨a,ha,b,hb,ab,xa,xb,ya,yb,total⟩ := four_point_completion cross cover only hx hy yx.symm
    let Q : Finset V := {x,y,a,b}
    have sub : Q⊆C := by simpa only [Q,insert_subset_iff,singleton_subset_iff] using And.intro hx ⟨hy,ha,hb⟩
    have cc : Q.card=4 := by simp [Q,yx.symm,xa,xb,ya,yb,ab]
    have sum : Q.sum id=u := by simpa [Q,yx.symm,xa,xb,ya,yb,ab,add_assoc] using total
    obtain ⟨inside,outside⟩ := quad_complement size cc sub sum
    exact ⟨inside,fun he => outside (he ▸ (show x∈Q by simp [Q]))⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0< C.card by omega)
  have h := (point x hx).1
  exact (point _ h).2 rfl

end Green51RootScarcity

#print axioms Green51RootScarcity.quad_complement
#print axioms Green51RootScarcity.five_impossible
