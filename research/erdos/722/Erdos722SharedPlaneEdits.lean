import Erdos722TwoColourDirectionCovers

/-! # Two independent vector tests for an origin plane carrying both colours -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem plane_generators (B : Block d) (hz : 0∈B.val) :
    ∃ a : Fin 2 → Cube d,(∀ i,a i≠0) ∧
      ∀ c v, PlanePass c v B ↔ ∀ i,slope c v (a i)=0 := by
  have more : 1<(B.val.erase 0).card := by
    rw [card_erase_of_mem hz,(cubeRule d).isBlockDesign.1 _ B.prop];decide
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp more
  obtain ⟨nx,bx⟩ := mem_erase.mp hx
  obtain ⟨ny,by'⟩ := mem_erase.mp hy
  let Q := cubeRule d
  have three := card_triple_eq_three_iff.mpr ⟨Ne.symm nx,Ne.symm ny,ne⟩
  have sz : (baseQuad Q 0 x y).card=4 := by
    rw [baseQuad,card_insert_of_notMem (Q.fresh (Ne.symm nx) (Ne.symm ny) ne),three]
  have eq : baseQuad Q 0 x y=B.val := eq_of_subset_of_card_le
    (insert_subset (((Q.mem_blocks _).mp B.prop).2 0 hz x bx y by')
      (insert_subset hz (insert_subset bx (singleton_subset_iff.mpr by'))))
    (by rw [sz,Q.isBlockDesign.1 _ B.prop])
  refine ⟨![x,y],fun i => by fin_cases i <;> assumption,fun c v => ?_⟩
  constructor
  · intro h i
    fin_cases i
    · exact h x bx
    · exact h y by'
  · intro h z mem
    rw [←eq] at mem
    change z∈insert (0+x+y) ({0,x,y} : Finset (Cube d)) at mem
    simp only [zero_add,mem_insert,mem_singleton] at mem
    have xx : slope c v x=0 := h 0
    have yy : slope c v y=0 := h 1
    rcases mem with rfl|rfl|rfl|rfl
    · simp [xx,yy]
    · exact map_zero _
    · exact xx
    · exact yy

theorem paired_plane {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e)
    (B : Block d) (hz : 0∈B.val) : ∃ a : Fin 2 → Cube d,(∀ i,a i≠0) ∧ ∀ v,
      (∀ i,VectorPass v (a i)) ↔ PlanePass c v B ∧ PlanePass e v B := by
  obtain ⟨a,nz,ok⟩ := plane_generators B hz
  exact ⟨a,nz,fun v => by simp only [both_bits hc he ne,forall_and,ok]⟩

#print axioms paired_plane
end
end Erdos722.DiagonalPeriods
