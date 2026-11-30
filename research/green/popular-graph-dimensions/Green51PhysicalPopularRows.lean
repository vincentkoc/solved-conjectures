import Green51ShellRepresentationCount
import Green51GraphDirectionInputs
import Green51CosetFunctionSamples

/-! # Ordered multiplicity in a graph and in its derivative rows -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51PopularLayers
namespace Green51PopularGraphDimensions
open scoped Pointwise Classical
local notation "F" => ZMod 2

noncomputable def popular {n : ℕ} (A : Finset (Cube n)) (h : ℕ) : Finset (Cube n) :=
  univ.filter fun z => h≤(representatives A z).card

theorem popular_subset {n h : ℕ} (A : Finset (Cube n)) (pos : 0<h) : popular A h⊆A+A := by
  intro z hz
  obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_le (mem_filter.mp hz).2)
  have hm := mem_filter.mp hx
  have h' := add_mem_add hm.2 hm.1
  simpa [add_assoc,ZModModule.add_self] using h'

noncomputable def graph_reps {x m : ℕ} (f : Cube x→Cube m) (a : Cube x) (u : Cube m) : Finset (Cube x) :=
  univ.filter fun t => f t+f (t+a)=u

theorem row_card {n x m : ℕ} (E : Cube n ≃+ Cube x×Cube m) (f : Cube x→Cube m) (a : Cube x) (u : Cube m) :
    (representatives (sample E.toEquiv f) (E.symm (a,u))).card=(graph_reps f a u).card := by
  let edge := fun t : Cube x => E.symm (t,f t)
  have inj : Function.Injective edge := fun i j eq => congrArg Prod.fst (E.symm.injective eq)
  have eq : (graph_reps f a u).image edge=representatives (sample E.toEquiv f) (E.symm (a,u)) := by
    ext z
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨t,mem_univ _,rfl⟩,mem_image.mpr ⟨a+t,mem_univ _,?_⟩⟩
      rw [show edge t=E.symm (t,f t) from rfl,←map_add]
      apply congrArg E.symm
      apply Prod.ext
      · rfl
      have tot := (mem_filter.mp ht).2
      change f t+f (t+a)=u at tot
      change f (a+t)=u+f t
      rw [←tot,add_right_comm,ZModModule.add_self,zero_add,add_comm a t]
    · intro h
      obtain ⟨hi,hj⟩ := mem_filter.mp h
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      obtain ⟨k,_,hk⟩ := mem_image.mp hj
      change E.symm (k,f k)=E.symm (a,u)+E.symm (t,f t) at hk
      rw [←E.symm.map_add] at hk
      have eps := E.symm.injective hk
      have ix := congrArg Prod.fst eps
      have oy := congrArg Prod.snd eps
      change k=a+t at ix
      change f k=u+f t at oy
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      change f t+f (t+a)=u
      rw [add_comm t a,←ix,oy,add_left_comm,ZModModule.add_self,add_zero]
  rw [←eq,card_image_of_injective _ inj]

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.popular
#print axioms Green51PopularGraphDimensions.popular_subset
#print axioms Green51PopularGraphDimensions.graph_reps
#print axioms Green51PopularGraphDimensions.row_card
