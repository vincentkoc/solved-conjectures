import Erdos722AffineSubfieldTransport

/-! A set containing zero and the full subfield secants of all its pairs
is an additive subgroup if the scalar field has at least three elements. -/
namespace Erdos722.SublineEmbeddings
open SublinePencils
variable {K : Type*} [Field K]

def secantClosed (E : Subfield K) (A : Set K) : Prop :=
  ∀ x∈A,∀ y∈A,line E x y ⊆ A

def secantAddGroup (E : Subfield K) (A : Set K) (zeroA : 0∈A)
    (closed : secantClosed E A) (c : E) (c0 : c≠0) (c1 : c≠1) : AddSubgroup K where
  carrier := A
  zero_mem' := zeroA
  add_mem' := by
    intro x y hx hy
    have h : x+y∈flat E 0 x y := ⟨1,1,by simp⟩
    obtain ⟨a,ha,b,hb,hab⟩ := (secants_fill E c c0 c1 0 x y _).mp h
    apply closed a (closed 0 zeroA x hx (by simpa only [line,sub_zero] using ha))
      b (closed 0 zeroA y hy (by simpa only [line,sub_zero] using hb)) hab
  neg_mem' := by
    intro x hx
    exact closed 0 zeroA x hx ⟨-1,by simp⟩

#print axioms secantClosed
#print axioms secantAddGroup
end Erdos722.SublineEmbeddings
