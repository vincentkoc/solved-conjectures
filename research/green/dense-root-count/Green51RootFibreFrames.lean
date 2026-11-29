import Green51ComplementaryFibrePairs
import Green51TripleMissing

/-! # Three independent directions forbid all seven of their nonzero sums in the opposite fibre -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51DirectionCounts Finset
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem forbidden_frame {C D B : Finset V} {u v z : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u)
    (nzv : v≠0) (nzz : z≠0) (nzs : v+z≠0)
    (hitv : v∈C+C) (hitz : z∈C+C) (hits : v+z∈C+C) :
    ∀ s : {t : ZMod 2 × ZMod 2 × ZMod 2 // t≠0}, space u v z s.val∉D+D := by
  have apart {t : V} (nz : t≠0) (hit : t∈C+C) : t∉D+D := fun h => nz (separated_squares cross cover only hit h)
  have shifted {t : V} (hit : t∈C+C) : u+t∉D+D := fun h =>
    opposite_excluded cross only hit h (by rw [add_left_comm,ZModModule.add_self,add_zero])
  have hole : u∉D+D := fun h => notMem_erase _ _ (cover ▸ mem_union_right _ h)
  have move : u+v+z=u+(v+z) := add_assoc ..
  rintro ⟨⟨i,j,k⟩,hn⟩
  have bit : ∀ s:ZMod 2, s=0 ∨ s=1 := by decide
  rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;> rcases bit k with rfl|rfl <;>
    simp_all [space,apart nzv hitv,apart nzz hitz,apart nzs hits,shifted hitv,shifted hitz,shifted hits,move] <;> exact False.elim (hn rfl)

theorem triple_frame {C D B : Finset V} {u : V} (hu : u≠0) (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) (size : 3≤C.card) :
    ∃ v z : V, Function.Injective (space u v z) ∧
      ∀ s : {t : ZMod 2 × ZMod 2 × ZMod 2 // t≠0}, space u v z s.val∉D+D := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (by omega : 2<C.card)
  let v := a+b
  let z := a+c
  have sum : v+z=b+c := by dsimp [v,z]; rw [add_add_add_comm,ZModModule.add_self,zero_add]
  have off {x y : V} (h : x≠y) : x+y≠0 := fun eq => h (add_right_cancel (eq.trans (ZModModule.add_self y).symm))
  have nv : v≠0 := off ab
  have nz : z≠0 := off ac
  have ns : v+z≠0 := sum ▸ off bc
  have hv : v∈C+C := add_mem_add ha hb
  have hz : z∈C+C := add_mem_add ha hc
  have hs : v+z∈C+C := sum ▸ add_mem_add hb hc
  have nu {x : V} (h : x∈C+C) : x≠u := (mem_erase.mp (cover ▸ mem_union_left _ h)).1
  have last : u+v≠z := fun eq => nu hs (by rw [←eq,add_left_comm,ZModModule.add_self,add_zero])
  exact ⟨v,z,space_inj hu nv nz (nu hv).symm (nu hz).symm (fun e => ns (e ▸ ZModModule.add_self _)) last,
    forbidden_frame cross cover only nv nz ns hv hz hs⟩

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.forbidden_frame
#print axioms Green51ExceptionalRoots.triple_frame
