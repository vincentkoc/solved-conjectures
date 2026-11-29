import Green51ReciprocalTagSupports

/-! # Complete binary labelings on four copies of a finite field -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green51FibreGraphs Green51SparseRootExamples
open scoped Classical Pointwise

abbrev Four := ZMod 2 × ZMod 2
variable {K : Type*} [Field K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]

omit [Module (ZMod 2) K] [DecidableEq K] in
theorem third_scale (size : 2<Fintype.card K) : ∃ a : K, a≠0 ∧ a≠1 := by
  classical
  by_contra! h
  have sub : (univ : Finset K)⊆{0,1} := by
    intro v _
    by_cases z : v=0 <;> simp [z,h v]
  have bound := card_le_card sub
  simp [zero_ne_one] at bound
  omega

theorem complete_four (size : 2<Fintype.card K) :
    ∃ f : K×Four → K, Complete f := by
  obtain ⟨s,ns,no⟩ := third_scale size
  let L : Finset Four := {0}
  let R : Finset Four := univ.erase 0
  let a : Four := (0,1)
  let b : Four := (1,0)
  let c : Four := (1,1)
  have full := tag_complete (K:=K) (L:=L) (R:=R) (by simp [L]) (by simp [L,R])
    (fun t ht => mem_add.mpr ⟨0,by simp [L],t,by simp [R,ht],zero_add _⟩) (a:=a) (b:=b) (c:=c)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ns no
  let f := reciprocalTag L s a b
  refine ⟨f,?_,?_⟩
  · intro v
    refine ⟨(v⁻¹,a),?_⟩
    simp [f,reciprocalTag,L,a,tagScale]
  · rintro w nw v
    obtain ⟨x,_,_,hx⟩ := full w nw v
    exact ⟨x,hx⟩

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.Four
#print axioms Green51ReciprocalLabels.third_scale
#print axioms Green51ReciprocalLabels.complete_four
