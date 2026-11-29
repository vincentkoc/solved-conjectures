import Green51IsolatedVerticalSum
import Green51CubeRootSize

/-! # A four-dimensional pattern with positive cover cost -/

namespace Green51FibreExamples
open Finset Green51FibreGraphs Green51FibreDefect
open scoped Pointwise
abbrev Four := Cube 4
def plane : Finset Four := univ.filter fun x => x 3=0
def tip : Four := fun i => if i=3 then 1 else 0
def allowed : Finset Four := insert tip plane
theorem spike_data : Good allowed plane ∧ plane.card=8 ∧ tip≠0 ∧ tip∈allowed ∧
    (∀ x∈allowed,x∈plane+plane ∨ x=tip) ∧ (∀ z∈allowed,z+tip∈allowed → z=0 ∨ z=tip) ∧ tip∉plane := by
  have zero : (0 : Four) ∈ plane := by simp [plane]
  have square : plane + plane ⊆ plane := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    have aa := (mem_filter.mp ha).2
    have bb := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _, by change a 3+b 3=0; rw [aa,bb,zero_add]⟩
  have tip_out : tip ∉ plane := by simp [tip,plane]
  have t_nonzero : tip ≠ 0 := fun eq => tip_out (eq ▸ zero)
  refine ⟨⟨zero, fun _ h => mem_insert_of_mem (square h)⟩, by decide +kernel, t_nonzero,
    mem_insert_self _ _, ?_, ?_, tip_out⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact Or.inr rfl
    · exact Or.inl (by simpa using add_mem_add zero h)
  · intro z hz hz'
    rcases mem_insert.mp hz with rfl|h
    · exact Or.inr rfl
    rcases mem_insert.mp hz' with eq|h'
    · exact Or.inl (add_right_cancel (eq.trans (zero_add tip).symm))
    · have a : z 3 = 0 := (mem_filter.mp h).2
      have bad : z 3 + tip 3 = 0 := (mem_filter.mp h').2
      simp [tip,a] at bad

theorem six_lost (n:ℕ) (room : 6 ≤ n) :
    ∃ A:Finset (Cube n×Four),Exact allowed A ∧ A.card+6=2^n*8 ∧
    ∀ B:Finset (Cube n×Four),Exact allowed B → B.card≤A.card := by
  classical
  obtain ⟨g,sz,ne,mem,all,iso,out⟩:=spike_data
  have zero:(0:Four)∈allowed := by decide +kernel
  have cap (B:Finset Four) (ok:Good allowed B) : B.card≤plane.card := by
    by_cases h:tip∈B
    · have hit:tip∈B+B := by simpa using add_mem_add ok.1 h
      rw [isolated_pair ok hit ne iso,sz]
      have small:=card_insert_le (0:Four) ({tip}:Finset Four)
      simp only [card_singleton] at small;omega
    · apply card_le_card
      intro z hz
      have sub:z∈allowed := ok.2 (by simpa using add_mem_add ok.1 hz)
      rcases mem_insert.mp sub with rfl|inside
      · contradiction
      · exact inside
  let C:Finset (Finset Four):={plane,{0,tip}}
  obtain ⟨cover,costeq,cheap⟩:=spike_cost g (by omega) ne mem all iso out
  obtain ⟨f,complete⟩:=inverse_cube_complete 4 n (by decide) room
  have count:Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_fun,F]
  have many:2≤2^n := by exact Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n by omega)
  have fits:C.card≤Fintype.card (Cube n) := by
    have small:=card_insert_le plane ({({0,tip}:Finset Four)}:Finset (Finset Four))
    simp only [card_singleton] at small
    dsimp only [C];omega
  obtain ⟨A,ok,eq⟩:=size_attained complete g cap cover fits
  have val:cost plane.card C=6 := by simpa only [sz] using costeq
  refine ⟨A,ok,?_,?_⟩
  · change A.card+cost plane.card C=Fintype.card (Cube n)*plane.card at eq
    rwa [val,sz,count] at eq
  · intro B hb
    have ub:=size_upper zero cap (fun D hD => show cost plane.card C ≤ cost plane.card D from by rw [val];simpa only [sz] using cheap D hD) hb
    omega
end Green51FibreExamples

#print axioms Green51FibreExamples.Four
#print axioms Green51FibreExamples.plane
#print axioms Green51FibreExamples.tip
#print axioms Green51FibreExamples.allowed
#print axioms Green51FibreExamples.spike_data
#print axioms Green51FibreExamples.six_lost
