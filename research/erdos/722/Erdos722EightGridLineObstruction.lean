import Erdos722ScalarGridPencil

/-! Rows and columns alone can all be straight while the diagonal fails.
The second scalar coordinate is independently conjugated by Frobenius. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils
variable {K : Type*} [Field K] [CharP K 2] (E : Subfield K) [Fintype E]

theorem eight_line_obstruction (se : Fintype.card E=4) (o u v : K) (pinj : Function.Injective (point E o u v)) :
    ∃ g : E → E → K,Function.Injective (fun p : E×E ↦ g p.1 p.2) ∧
      (∀ j,straight E (fun i ↦ g i j)) ∧ (∀ i,straight E (g i)) ∧ ¬straight E (fun i ↦ g i i) := by
  let s := frobeniusEquiv E 2
  let g (i j : E) := point E o u v (i,s j)
  have st := affine_grid_straight E o u v
  have inj : Function.Injective (fun p : E×E ↦ g p.1 p.2) := by
    intro a b eq
    have h : (a.1,s a.2)=(b.1,s b.2) := pinj eq
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    exact Prod.ext x (s.injective y)
  refine ⟨g,inj,fun j ↦ st.1 (s j),?_,?_⟩
  · intro i a b ne
    have eq : range (g i)=range (fun j : E ↦ point E o u v (i,j)) := by
      ext x
      exact ⟨fun ⟨j,hj⟩ ↦ ⟨s j,hj⟩,fun ⟨j,hj⟩ ↦ ⟨s.symm j,by simpa [g] using hj⟩⟩
    exact eq.trans (st.2.1 i (s a) (s b) (s.injective.ne ne))
  · intro diag
    obtain ⟨c,c0,c1⟩ := third_of_card (V:=E) (by omega : 2<Fintype.card E) 0 1
    have on : g c c∈line E (g 0 0) (g 1 1) := diag 0 1 zero_ne_one ▸ mem_range_self c
    obtain ⟨t,ht⟩ := on
    have eq : (c,s c)=blend (0,0) (1,1) t := pinj (by
      rw [point_blend];simpa only [g,map_zero,map_one] using ht)
    have h1 : c=t := by simpa [blend] using congrArg Prod.fst eq
    have h2 : s c=t := by simpa [blend] using congrArg Prod.snd eq
    have sq : c*c=c := by simpa only [s,frobeniusEquiv_def,pow_two] using h2.trans h1.symm
    exact c1 (mul_left_cancel₀ c0 (sq.trans (mul_one c).symm))

#print axioms eight_line_obstruction
end Erdos722.TransversalGrids
