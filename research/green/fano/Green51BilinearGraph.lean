import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! # Missing directions of a binary bilinear graph -/

namespace Green51FanoGraphs
open Finset
open scoped Classical Pointwise
variable {K : Type*} [Field K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]
abbrev V (K : Type*) (t : ℕ) := Fin t → K
abbrev Ambient (K : Type*) (t : ℕ) := V K t × V K t × K

def point {t : ℕ} (x y : V K t) : Ambient K t := (x,y,x ⬝ᵥ y)
def graph (t : ℕ) : Finset (Ambient K t) := univ.image (fun u : V K t × V K t => point u.1 u.2)

theorem point_mem {t : ℕ} (x y : V K t) : point x y ∈ graph t :=
  mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩

theorem graph_card (t : ℕ) : (graph (K:=K) t).card = Fintype.card (V K t) ^ 2 := by
  have inj : Function.Injective (fun u : V K t × V K t => point u.1 u.2) :=
    fun x y h => Prod.ext (congrArg (fun a : Ambient K t => a.1) h) (congrArg (fun a : Ambient K t => a.2.1) h)
  rw [graph,card_image_of_injective _ inj,card_univ,Fintype.card_prod,pow_two]

theorem sum_iff {t : ℕ} (x y : V K t) (c : K) :
    (x,y,c) ∈ graph (K:=K) t + graph (K:=K) t ↔ x ≠ 0 ∨ y ≠ 0 ∨ c=0 := by
  classical
  constructor
  · intro h
    by_contra! bad
    obtain ⟨r,hr,s,hs,eq⟩ := mem_add.mp h
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hs
    have eu : a+u=0 := (congrArg Prod.fst eq).trans bad.1
    have ev : b+v=0 := (congrArg (fun z : Ambient K t => z.2.1) eq).trans bad.2.1
    have aa : a=u := add_right_cancel (eu.trans (ZModModule.add_self u).symm)
    have bb : b=v := add_right_cancel (ev.trans (ZModModule.add_self v).symm)
    subst a;subst b
    have endpt : (u ⬝ᵥ v)+(u ⬝ᵥ v)=c := congrArg (fun z : Ambient K t => z.2.2) eq
    exact bad.2.2 (endpt.symm.trans (ZModModule.add_self _))
  · intro h
    by_cases nx : x ≠ 0
    · obtain ⟨i,hi⟩ : ∃ i,x i ≠ 0 := by simpa [funext_iff] using nx
      let z : V K t := Pi.single i ((c - x ⬝ᵥ y)/x i)
      have dz : x ⬝ᵥ z = c - x ⬝ᵥ y := by rw [show z=_ from rfl,dotProduct_single]; field_simp
      refine mem_add.mpr ⟨_,point_mem 0 z,_,point_mem x (y+z),?_⟩
      apply Prod.ext
      · exact zero_add _
      apply Prod.ext
      · change z+(y+z)=y
        rw [add_left_comm,ZModModule.add_self,add_zero]
      · change (0 ⬝ᵥ z) + x ⬝ᵥ (y+z)=c
        rw [zero_dotProduct,zero_add,dotProduct_add,dz]; abel
    · have ex : x=0 := not_not.mp nx
      subst x
      by_cases ny : y ≠ 0
      · obtain ⟨i,hi⟩ : ∃ i,y i ≠ 0 := by simpa [funext_iff] using ny
        let z : V K t := Pi.single i (c / y i)
        have dz : z ⬝ᵥ y=c := by rw [show z=_ from rfl,single_dotProduct]; field_simp
        refine mem_add.mpr ⟨_,point_mem z 0,_,point_mem z y,?_⟩
        exact Prod.ext (ZModModule.add_self _) (Prod.ext (zero_add _) (by simpa [point,dotProduct_zero] using dz))
      · have ey := not_not.mp ny
        subst y
        have ec : c=0 := by simpa using h
        subst c
        exact mem_add.mpr ⟨_,point_mem (0:V K t) 0,_,point_mem (0:V K t) 0,by simp [point]⟩
end Green51FanoGraphs

#print axioms Green51FanoGraphs.V
#print axioms Green51FanoGraphs.Ambient
#print axioms Green51FanoGraphs.point
#print axioms Green51FanoGraphs.graph
#print axioms Green51FanoGraphs.point_mem
#print axioms Green51FanoGraphs.graph_card
#print axioms Green51FanoGraphs.sum_iff
