import Green33AbelianBoundedDefect
import Mathlib
/-! The exceptional odd order gives the equality case of the abelian Cayley Moore bound. -/
namespace Green33PerfectCayley
open Finset Green33ReflectionRigidity Green33AbelianDefect
open scoped Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem odd_fixed (A:Finset G) (c:G) (stable:reflectedPart A c=A) (odd:Odd A.card) :
    ∃ w∈A,c-w=w := by
  classical
  have flip (x:G) (hx:x∈A):c-x∈A:=(mem_filter.mp (stable.symm ▸ hx : x∈reflectedPart A c)).2
  by_contra! none
  let idx:=Fintype.equivFin G
  let B:=A.filter (fun x=>idx x < idx (c-x))
  let C:=A.filter (fun x=>idx (c-x) < idx x)
  have bij:B.image (fun x=>c-x)=C := by
    ext x
    constructor
    · rintro h
      obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      obtain ⟨inside,lt⟩:=mem_filter.mp hy
      exact mem_filter.mpr ⟨flip _ inside,by simpa only [sub_sub_cancel] using lt⟩
    · intro hx
      obtain ⟨inside,lt⟩:=mem_filter.mp hx
      exact mem_image.mpr ⟨c-x,mem_filter.mpr ⟨flip _ inside,by simpa only [sub_sub_cancel] using lt⟩,sub_sub_cancel ..⟩
  have equal:C.card=B.card:=by rw [←bij];exact card_image_of_injective _ (fun x y eq=>by simpa only [sub_right_inj] using eq)
  have part:A=B∪C:=by
    ext x
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (fun h : idx x=idx (c-x)=>none x hx (idx.injective h).symm) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    · intro hx
      rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
  have dis:Disjoint B C:=Finset.disjoint_left.mpr (fun x b c=>(mem_filter.mp b).2.not_gt (mem_filter.mp c).2)
  have count:=congrArg Finset.card part
  rw [card_union_of_disjoint dis,equal] at count
  rcases odd with ⟨i,id⟩;omega

def perfectCayley (n:ℕ):Prop :=
  ∃ (G:Type) (_:AddCommGroup G) (_:Fintype G) (_:DecidableEq G),∃ S:Finset G,
    0∉S ∧ (∀ x∈S,-x∈S) ∧ S.card=2*n ∧ insert 0 S+insert 0 S=univ ∧
    Fintype.card G=2*n^2+2*n+1

theorem reflected_perfect (A:Finset G) (c:G) (stable:reflectedPart A c=A) (full:A+A=univ)
    (n:ℕ) (size:A.card=2*n+1) (ord:Fintype.card G=2*n^2+2*n+1) : perfectCayley n := by
  classical
  obtain ⟨w,inside,fixed⟩:=odd_fixed A c stable ⟨n,size⟩
  let T:=A.image (fun x=>x-w)
  have zero:(0:G)∈T:=mem_image.mpr ⟨w,inside,sub_self w⟩
  have tc:T.card=A.card:=card_image_of_injective _ (fun x y eq=>sub_left_inj.mp eq)
  have symm (z:G) (h:z∈T):-z∈T:=by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    have fx:c-x∈A:=(mem_filter.mp (stable.symm ▸ hx : x∈reflectedPart A c)).2
    exact mem_image.mpr ⟨c-x,fx,by rw [sub_eq_iff_eq_add.mp fixed];abel⟩
  have total:T+T=univ:=eq_univ_of_forall (fun x=>by
    obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp (full.symm ▸ mem_univ (x+w+w) : x+w+w∈A+A)
    exact mem_add.mpr ⟨a-w,mem_image_of_mem _ ha,b-w,mem_image_of_mem _ hb,by rw [show (a-w)+(b-w)=(a+b)-w-w by abel,eq];abel⟩)
  refine ⟨G,inferInstance,inferInstance,inferInstance,T.erase 0,by simp,?_,?_,?_,ord⟩
  · intro x hx;exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1,symm _ (mem_erase.mp hx).2⟩
  · rw [card_erase_of_mem zero,tc,size];omega
  · rwa [insert_erase zero]
#print axioms reflected_perfect
end Green33PerfectCayley
