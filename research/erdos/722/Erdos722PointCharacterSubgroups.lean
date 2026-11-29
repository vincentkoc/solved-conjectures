import Erdos722LabelledTranslationSubgroups
import Erdos722SimpleCharacterCount

/-! # Binary characters parametrize all index-two subgroups of a maximal point group -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem pointMap_zero (g : Gauge d) : pointMap g 0=1 := by
  change (fourLabels d).permCongrHom (pointForm 1 1 (field g 0))=1
  rw [map_zero]
  rw [←(fourLabels d).permCongrHom.map_one]
  apply congrArg (fourLabels d).permCongrHom
  apply Equiv.ext
  intro z
  change (z.1,move 1 z.2+0)=z
  rw [move_one,add_zero]

theorem pointMap_add (g : Gauge d) (v w : Datum d) : pointMap g (v+w)=pointMap g v*pointMap g w := by
  change (fourLabels d).permCongrHom (pointForm 1 1 (field g (v+w)))=
    (fourLabels d).permCongrHom (pointForm 1 1 (field g v))*(fourLabels d).permCongrHom (pointForm 1 1 (field g w))
  rw [map_add,←(fourLabels d).permCongrHom.map_mul]
  apply congrArg (fourLabels d).permCongrHom
  apply Equiv.ext
  rintro ⟨i,x⟩
  change (i,move 1 x+(field g v i+field g w i))=(i,move 1 (move 1 x+field g w i)+field g v i)
  rw [move_one,move_one]
  congr 1
  abel

def cutGroup (g : Gauge d) (m : Datum d) : Subgroup (Perm (Fin (4*2^d))) where
  carrier := {p | ∃ v,form m v=0 ∧ pointMap g v=p}
  one_mem' := ⟨0,map_zero _,pointMap_zero g⟩
  mul_mem' := by
    rintro _ _ ⟨v,V,rfl⟩ ⟨w,W,rfl⟩
    exact ⟨v+w,by rw [map_add,V,W,zero_add],pointMap_add ..⟩
  inv_mem' := by
    rintro _ ⟨v,ok,rfl⟩
    refine ⟨-v,by rw [map_neg,ok,neg_zero],?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [←pointMap_add,neg_add_cancel,pointMap_zero]

theorem pointMap_cut (g : Gauge d) (m v : Datum d) : pointMap g v∈cutGroup g m ↔ form m v=0 := by
  constructor
  · rintro ⟨w,ok,eq⟩
    exact (pointMap_injective g eq) ▸ ok
  · exact fun h => ⟨v,h,rfl⟩

theorem cut_injective (g : Gauge d) : Function.Injective (cutGroup g) := by
  intro m n eq
  exact same_kernel fun v => (pointMap_cut g m v).symm.trans (eq ▸ pointMap_cut g n v)

theorem cut_le (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (m : Datum d) :
    cutGroup g m≤automorphisms (design d hd (cosets g u)) := by
  rintro p ⟨v,_,rfl⟩
  exact (centre_points hd g u _).mpr ⟨v,rfl⟩

theorem cut_index (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {m : Datum d} (nz : m≠0) :
    (cutGroup g m).relIndex (automorphisms (design d hd (cosets g u)))=2 := by
  obtain ⟨z,off⟩ := form_active nz
  apply Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
  refine ⟨pointMap g z,(centre_points hd g u _).mpr ⟨z,rfl⟩,fun h => off ((pointMap_cut ..).mp h),?_⟩
  intro p hp
  obtain ⟨v,rfl⟩ := (centre_points hd g u _).mp hp
  rw [←pointMap_add,pointMap_cut,pointMap_cut,map_add]
  exact (show ∀ a b : ZMod 2,b≠0 → a+b=0 ∨ a=0 by decide) _ _ off

theorem all_index_two (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) (sub : K≤automorphisms (design d hd (cosets g u)))
    (index : K.relIndex (automorphisms (design d hd (cosets g u)))=2) :
    ∃ m : Datum d,m≠0 ∧ cutGroup g m=K := by
  let A := automorphisms (design d hd (cosets g u))
  have inside (v : Datum d) : pointMap g v∈A := (centre_points hd g u _).mpr ⟨v,rfl⟩
  have parity (v w : Datum d) : pointMap g (v+w)∈K ↔ (pointMap g v∈K ↔ pointMap g w∈K) := by
    rw [pointMap_add]
    exact (K.subgroupOf A).mul_mem_iff_of_index_two (a:=⟨_,inside v⟩) (b:=⟨_,inside w⟩) index
  let L : Datum d →+ ZMod 2 :=
    { toFun := fun v => if pointMap g v∈K then 0 else 1
      map_zero' := by simp [pointMap_zero]
      map_add' := by
        intro v w
        by_cases a : pointMap g v∈K <;> by_cases b : pointMap g w∈K <;> simp [parity,a,b]; decide }
  have test (v : Datum d) : form (mask L) v=0 ↔ pointMap g v∈K := by rw [form_mask];simp [L]
  refine ⟨mask L,?_,?_⟩
  · obtain ⟨p,inA,out,_⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp index
    obtain ⟨v,rfl⟩ := (centre_points hd g u _).mp inA
    intro zero
    apply out ((test v).mp ?_)
    rw [zero]
    simp [form,dot]
  · ext p
    constructor
    · rintro ⟨v,zero,rfl⟩
      exact (test v).mp zero
    · intro h
      obtain ⟨v,rfl⟩ := (centre_points hd g u _).mp (sub h)
      exact ⟨v,(test v).mpr h,rfl⟩

#print axioms cut_injective
#print axioms cut_index
#print axioms all_index_two
end
end Erdos722.IndexTwoMotions
