import Green53QuadraticGraphDifferences
import Green53AffineQuotientChannels

/-! # Spanning complementary graph masks for a common missing pair sum -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {X : Type*} [Fintype X] [AddCommGroup X] [Module F X]

noncomputable def graph_mask (q : X→F) := univ.image (fun x => (x,q x))

theorem graph_mem (q : X→F) (z : X×F) : z∈graph_mask q ↔ z.2=q z.1 := by
  rcases z with ⟨x,b⟩
  simp [graph_mask,eq_comm]

theorem graph_size (q : X→F) : (graph_mask q).card=Fintype.card X := by
  rw [graph_mask,card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg Prod.fst h

theorem graph_overlap (q : X→F) (u : X) (a : F) :
    overlap_count (graph_mask q) (u,a)=derivative_count q u a := by
  classical
  letI : DecidableEq (X×F) := Classical.decEq _
  unfold overlap_count derivative_count
  apply card_bij' (fun z _ => z.1) (fun x _ => (x,q x))
  · intro z hz
    obtain ⟨orig,next⟩ := (mem_filter.mp hz).2
    have h := (graph_mem q _).mp next
    change z.2+a=q (z.1+u) at h
    rw [(graph_mem q z).mp orig] at h
    exact mem_filter.mpr ⟨mem_univ _,by rw [←h,add_right_comm,ZModModule.add_self,zero_add]⟩
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,(graph_mem q _).mpr rfl,(graph_mem q _).mpr ?_⟩
    change q x+a=q (x+u)
    rw [←(mem_filter.mp hx).2,add_left_comm,ZModModule.add_self,add_zero]
  · intro z hz
    exact Prod.ext rfl ((graph_mem q _).mp (mem_filter.mp hz).2.1).symm
  · simp

theorem graph_escape (q : X→F) {x y : X×F} (hx : x∈graph_mask q) (hy : y∈graph_mask q) :
    x+y≠(0,1) := by
  intro eqn
  have same : x.1=y.1 := by
    have h := congrArg Prod.fst eqn
    change x.1+y.1=0 at h
    calc
      x.1=x.1+(y.1+y.1) := by rw [ZModModule.add_self,add_zero]
      _ = y.1 := by rw [←add_assoc,h,zero_add]
  have bits := congrArg Prod.snd eqn
  change x.2+y.2=1 at bits
  rw [(graph_mem q x).mp hx,(graph_mem q y).mp hy,same,ZModModule.add_self] at bits
  exact zero_ne_one bits

theorem graph_generators (q : X→F) (bad : ∃ a b,q (a+b)≠q a+q b) :
    ∃ g : Fin (Fintype.card X)→X×F,(∀ j,g j∈graph_mask q) ∧ Function.Surjective (combine g) := by
  classical
  let e := Fintype.equivFin X
  let g (j : Fin (Fintype.card X)) := (e.symm j,q (e.symm j))
  have graph (a : X) : (a,q a)∈(combine g).range :=
    ⟨unit_word (e a),by simp [combine_column,g]⟩
  obtain ⟨a,b,ne⟩ := bad
  have bit : q a+q b+q (a+b)=1 :=
    (show ∀ x y z:F,z≠x+y → x+y+z=1 from by decide) _ _ _ ne
  have one : (0,1)∈(combine g).range := by
    have sum := (combine g).range.add_mem ((combine g).range.add_mem (graph a) (graph b)) (graph (a+b))
    simpa [Prod.mk_add_mk,ZModModule.add_self,bit] using sum
  refine ⟨g,fun j => (graph_mem q _).mpr rfl,?_⟩
  rintro ⟨x,v⟩
  by_cases right : v=q x
  · simpa [right] using graph x
  · have flip := (combine g).range.add_mem (graph x) one
    have vb : q x+1=v := (show ∀ a b:F,b≠a → a+1=b from by decide) _ _ right
    simpa [Prod.mk_add_mk,vb] using flip

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.graph_mask
#print axioms Green53CriticalPairCodimension.graph_mem
#print axioms Green53CriticalPairCodimension.graph_size
#print axioms Green53CriticalPairCodimension.graph_overlap
#print axioms Green53CriticalPairCodimension.graph_escape
#print axioms Green53CriticalPairCodimension.graph_generators
