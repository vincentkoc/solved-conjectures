import Green51LineProjectionPairs

/-! # The change in monochromatic edge weight when one label moves -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51WeightedClasses

variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

def edge (w : I → I → ℕ) (f : I → C) (u v : I) : ℕ :=
  if f u=f v then w u v else 0

def energy (w : I → I → ℕ) (f : I → C) : ℕ := ∑ u : I,∑ v : I,edge w f u v

def load (w : I → I → ℕ) (f : I → C) (i : I) (a : C) : ℕ :=
  ∑ v ∈ (univ.erase i),if f v=a then w i v else 0

def outside (w : I → I → ℕ) (f : I → C) (i : I) : ℕ :=
  ∑ u ∈ univ.erase i,∑ v ∈ univ.erase i,edge w f u v

theorem split_energy (w : I → I → ℕ) (sym : ∀ u v,w u v=w v u) (f : I → C) (i : I) :
    energy w f=outside w f i+2*load w f i (f i)+w i i := by
  classical
  let S := (univ : Finset I).erase i
  have cut (g : I → ℕ) : ∑ u : I,g u=(∑ u ∈ S,g u)+g i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have diagonal : edge w f i i=w i i := by simp [edge]
  have left : ∑ u ∈ S,edge w f i u=load w f i (f i) := by
    apply sum_congr rfl
    intro u _
    simp only [edge,eq_comm (a := f i)]
  have right : ∑ u ∈ S,edge w f u i=load w f i (f i) := by
    apply sum_congr rfl
    intro u _
    simp only [edge,sym u i]
  calc
    energy w f = (∑ u ∈ S,((∑ v ∈ S,edge w f u v)+edge w f u i))+
      ((∑ v ∈ S,edge w f i v)+edge w f i i) := by
       rw [energy,cut (fun u => ∑ v : I,edge w f u v)]
       congr 1
       · exact sum_congr rfl (fun u _ => cut (edge w f u))
       · exact cut (edge w f i)

    _ = _ := by rw [sum_add_distrib,left,right,diagonal];change outside w f i+_+_=_;omega

theorem update_energy (w : I → I → ℕ) (sym : ∀ u v,w u v=w v u) (f : I → C) (i : I) (a : C) :
    energy w (Function.update f i a)=outside w f i+2*load w f i a+w i i := by
  classical
  let g := Function.update f i a
  have same {j} (hj : j ∈ univ.erase i) : g j=f j := Function.update_of_ne (mem_erase.mp hj).1 _ _
  have ext : outside w g i=outside w f i := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp only [edge,same hu,same hv]
  have row : load w g i (g i)=load w f i a := by
    apply sum_congr rfl
    intro u hu
    simp only [same hu,g,Function.update_self]
  exact (split_energy w sym g i).trans (by rw [ext,row])

end Green51WeightedClasses

#print axioms Green51WeightedClasses.split_energy
#print axioms Green51WeightedClasses.update_energy
