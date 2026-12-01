import Erdos722SeparatedGridFunctions

/-! A single straight diagonal forces the two coordinate permutations
of a row-column grid to coincide after normalization. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils
variable {S L : Type*} [Field S] [Field L]

theorem grid_normal_form (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    (inj : Function.Injective (fun p : S×S ↦ g p.1 p.2)) (c : S) (c0 : c≠0) (c1 : c≠1) :
    let o := g 0 0
    let P := point F o (g 1 0-o) (g 0 1-o)
    Function.Injective P ∧ ∃ e : S ≃ F,e 0=0 ∧ e 1=1 ∧ ∀ i j : S,g i j=P (e i,e j) := by
  let o := g 0 0
  let P := point F o (g 1 0-o) (g 0 1-o)
  obtain ⟨pi,z,rep,oo,east,north⟩ := grid_coordinates F g test inj c c0 c1
  have axes := axis_coordinate_tests F g test inj pi z rep oo east north
  have sep := separated_grid F g test pi z rep axes
  let a (i : S) := (z i 0).1
  let b (j : S) := (z 0 j).2
  have a0 : a 0=0 := congrArg Prod.fst oo
  have a1 : a 1=1 := congrArg Prod.fst east
  have b1 : b 1=1 := congrArg Prod.snd north
  have coord (i j : S) : z i j=(a i,b j) := sep i j
  have diag (i : S) : a i=b i := by
    have on : g i i∈line F (g 0 0) (g 1 1) := test.2.2 0 1 zero_ne_one ▸ mem_range_self i
    obtain ⟨t,ht⟩ := on
    have eq : z i i=blend (z 0 0) (z 1 1) t := pi (by rw [←rep,point_blend,←rep,←rep];exact ht)
    rw [coord,oo,coord 1 1,a1,b1] at eq
    exact (show a i=t by simpa [blend] using congrArg Prod.fst eq).trans
      (show b i=t by simpa [blend] using congrArg Prod.snd eq).symm
  have ai : Function.Injective a := by
    intro i j eq
    apply congrArg Prod.fst (inj (a₁:=(i,0)) (a₂:=(j,0)) _)
    change g i 0=g j 0
    exact (rep i 0).trans ((congrArg P (by rw [coord i 0,coord j 0,eq])).trans (rep j 0).symm)
  have onto : Function.Surjective a := by
    intro t
    obtain ⟨k,hk⟩ := grid_interpolates F pi (fun x ↦ g x 0) (fun x ↦ z x 0) (fun x ↦ rep x 0)
      (test.1 0) zero_ne_one t
    rw [oo,east] at hk
    exact ⟨k,by simpa [a,blend] using congrArg Prod.fst hk⟩
  refine ⟨pi,Equiv.ofBijective a ⟨ai,onto⟩,a0,a1,?_⟩
  intro i j
  change g i j=P (a i,a j)
  rw [rep,coord,diag j]

#print axioms grid_normal_form
end Erdos722.TransversalGrids
