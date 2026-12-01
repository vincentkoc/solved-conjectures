import Green51RegularSlopeSelection

/-! # Two complementary binary field directions at each slope -/

open scoped Pointwise

open Finset Green51ExactMasks
open scoped Classical Pointwise

namespace Green51RepeatedAxes

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def line (m : K) : Finset (K × K) := univ.filter fun x => slope m x=0

theorem line_card (m : K) : (line m).card=Fintype.card K := by
  let e : K ↪ K × K := ⟨fun x => (x,m*x),fun _ _ eq => congrArg Prod.fst eq⟩
  have eq : line m=univ.map e := by
    ext z
    constructor
    · intro h
      have val : z.2=m*z.1 := sub_eq_zero.mp (mem_filter.mp h).2
      exact mem_map.mpr ⟨z.1,mem_univ _,Prod.ext rfl val.symm⟩
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,sub_self _⟩
  rw [eq,card_map,card_univ]

def first (m : K) (z : K × K) : K × K :=
  let t := (m+1)*z.1-z.2
  (t,m*t)

def second (m : K) (z : K × K) : K × K := z-first m z

theorem split_coordinate (m : K) (z : K × K) :
    first m z ∈ line m ∧ second m z ∈ line (m+1) ∧ first m z + second m z = z := by
  refine ⟨mem_filter.mpr ⟨mem_univ _,sub_self _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change z.2-m*((m+1)*z.1-z.2)-(m+1)*(z.1-((m+1)*z.1-z.2))=0
    ring
  · simp [second]

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.line_card
#print axioms Green51RepeatedAxes.split_coordinate
