import Green51FibreEnumerations
import Green51ComplementaryFibrePairs
import Green51SmallFibreCertificates
import Green51NinePointCertificate

/-! # Admissible cardinalities of fibres in a one-hole root -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green51OneHoleRoots
open scoped Classical Pointwise

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem layout_of_root {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) (two : 1<C.card) :
    ∃ L : ℕ → V, Layout C.card L := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<C.card by omega)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne two x
  obtain ⟨a,ha,b,hb,ab,xa,xb,ya,yb,total⟩ := four_point_completion cross cover only hx hy yx.symm
  let Q : Finset V := {x,y,a,b}
  let rest := C\Q
  let xs := x::y::a::b::rest.toList
  have sub : Q⊆C := by simpa only [Q,insert_subset_iff,singleton_subset_iff] using And.intro hx ⟨hy,ha,hb⟩
  have count : Q.card=4 := by simp [Q,yx.symm,xa,xb,ya,yb,ab]
  have restsize := card_sdiff_of_subset sub
  have cap := card_le_card sub
  have len : xs.length=C.card := by simp only [xs,rest,List.length_cons,length_toList]; omega
  have miss {v : V} (hv : v∈Q) : v∉rest.toList := by
    exact fun h => (mem_sdiff.mp (mem_toList.mp h)).2 hv
  have distinct : xs.Nodup := by
    simp [xs,List.nodup_cons,xa,xb,ya,yb,ab,yx.symm,miss (show x∈Q by simp [Q]),
      miss (show y∈Q by simp [Q]),miss (show a∈Q by simp [Q]),miss (show b∈Q by simp [Q]),rest.nodup_toList]
  have same (z : V) : z∈xs ↔ z∈C := by
    change z∈x::y::a::b::rest.toList ↔ _
    simp only [List.mem_cons,mem_toList,rest,mem_sdiff]
    have quad : z∈Q ↔ z=x ∨ z=y ∨ z=a ∨ z=b := by simp [Q]
    grind
  have apart (v w : V) (hv : v∈C) (hw : w∈C) : v+w≠u :=
    (mem_erase.mp (cover ▸ mem_union_left (D+D) (add_mem_add hv hw))).1
  have nz : u≠0 := fun eq => apart _ _ hx hx ((ZModModule.add_self _).trans eq.symm)
  refine ⟨labelsFromList xs u, len ▸ layout_of_list (show 4≤xs.length by omega) distinct nz
    (fun v hv w hw => apart v w ((same _).mp hv) ((same _).mp hw)) ?_ ?_⟩
  · simpa only [xs,List.getD_cons_zero,List.getD_cons_succ] using total
  · intro v hv w hw diff
    obtain ⟨s,hs,t,ht,props⟩ := four_point_completion cross cover only ((same _).mp hv) ((same _).mp hw) diff
    exact ⟨s,(same _).mpr hs,t,(same _).mpr ht,props⟩

theorem admissible_size {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) (two : 1<C.card) :
    C.card=4 ∨ C.card=8 ∨ 10≤C.card := by
  obtain ⟨L,h⟩ := layout_of_root cross cover only two
  have four := h.four
  by_contra! bad
  have sizes : C.card=5 ∨ C.card=6 ∨ C.card=7 ∨ C.card=9 := by omega
  rcases sizes with e|e|e|e
  · exact impossible_of_certificate certificate5 L (e ▸ h)
  · exact impossible_of_certificate certificate6 L (e ▸ h)
  · exact impossible_of_certificate certificate7 L (e ▸ h)
  · exact impossible_of_certificate certificate9 L (e ▸ h)

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.layout_of_root
#print axioms Green51PossibleRootFibres.admissible_size
