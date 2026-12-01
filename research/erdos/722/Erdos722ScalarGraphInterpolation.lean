import Erdos722TwoScalarGraphGenerators
import Erdos722TransversalGridNormalForm

/-! One straight graph reads a complete scalar identity in the
coordinates supplied by the rows, columns and main diagonal. -/
namespace Erdos722.ScalarGraphTests
open Set TransversalGrids SublinePencils
variable {S L : Type*} [Field S] [Field L]

theorem graph_interpolation (F : Subfield L) (o v w : L) (pi : Function.Injective (point F o v w))
    (e : S ≃ F) (e0 : e 0=0) (e1 : e 1=1) (T : S → S)
    (test : straight F (fun x : S ↦ point F o v w (e x,e (T x)))) (x : S) :
    e (T x)=e (T 0)+e x*(e (T 1)-e (T 0)) := by
  let h (s : S) := point F o v w (e s,e (T s))
  have on : h x∈line F (h 0) (h 1) := test 0 1 zero_ne_one ▸ mem_range_self x
  obtain ⟨t,ht⟩ := on
  have eq : (e x,e (T x))=blend (e 0,e (T 0)) (e 1,e (T 1)) t := by
    apply pi
    rw [point_blend]
    exact ht
  have par : e x=t := by simpa [blend,e0,e1] using congrArg Prod.fst eq
  exact par.symm ▸ congrArg Prod.snd eq

theorem primitive_grid_coordinates [CharP S 2] [CharP L 2] (F : Subfield L)
    (g : S → S → L) (grid : gridTests F g) (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2))
    (c : S) (c0 : c≠0) (c1 : c≠1) (a : S) (gen : ∀ x : S,x≠0 → ∃ n : ℕ,a^n=x)
    (shift : straight F (fun x : S ↦ g x (x+1))) (slope : straight F (fun x : S ↦ g x (a*x))) :
    ∃ σ : S ≃+* F,∀ i j : S,g i j=point F (g 0 0) (g 1 0-g 0 0) (g 0 1-g 0 0) (σ i,σ j) := by
  obtain ⟨pi,e,e0,e1,rep⟩ := grid_normal_form F g grid inj c c0 c1
  have graph (T : S → S) (test : straight F (fun x : S ↦ g x (T x))) :=
    graph_interpolation F _ _ _ pi e e0 e1 T (by simpa only [←rep] using test)
  have plus (x : S) : e (x+1)=e x+1 := by
    simpa only [zero_add,CharTwo.add_self_eq_zero,e0,e1,zero_sub,CharTwo.neg_eq,mul_one,add_comm] using
      graph (fun i : S ↦ i+1) shift x
  have times (x : S) : e (a*x)=e a*e x := by
    simpa only [mul_zero,mul_one,e0,sub_zero,zero_add,mul_comm] using graph (fun i : S ↦ a*i) slope x
  obtain ⟨σ,hs⟩ := two_graph_isomorphism e e0 e1 a gen plus times
  exact ⟨σ,fun i j ↦ by rw [hs,hs];exact rep i j⟩

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.graph_interpolation
#print axioms Erdos722.ScalarGraphTests.primitive_grid_coordinates
