import Erdos722AffinePencilBlocks
import Erdos722AffineFrameWalkComponents

/-! Four finite points and the pole lie on one scalar block exactly when the
second affine frame is obtained from the first by a change of scalar coordinates. -/
namespace Erdos722.CompositumPencils
open Finset OnePoint SublinePencils
variable {V : Type*}

def shareBlock (D : Finset (Finset V)) (t : V) (f g : V × V) : Prop :=
  ∃ B∈D,t∈B ∧ f.1∈B ∧ f.2∈B ∧ g.1∈B ∧ g.2∈B

def properFrame (t : V) (f : V × V) : Prop := f.1≠t ∧ f.2≠t ∧ f.1≠f.2

def pencilStep (D : Finset (Finset V)) (t : V) (f g : V × V) : Prop :=
  properFrame t f ∧ properFrame t g ∧ shareBlock D t f g

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def finiteFrame (x u : K) : OnePoint K × OnePoint K := (↑x,↑(x+u))

omit [DecidableEq K] [Fintype K] in
theorem proper_finite (x u : K) : properFrame ∞ (finiteFrame x u) ↔ u≠0 := by
  simp [properFrame,finiteFrame]

theorem scale_pencil_block (E : Subfield K) [Fintype E] (x u : K) (hu : u≠0) :
    ∃ B∈design E,∞∈B ∧ ∀ z : K,(↑z : OnePoint K)∈B ↔ ∃ a∈E,z=x+u*a := by
  have ne : x≠x+u := by simpa using hu
  obtain ⟨B,hB,hi,hm⟩ := affine_block E ne
  refine ⟨B,hB,hi,fun z ↦ (hm z).trans ?_⟩
  change (∃ a : E,z=x+(a:K)*(x+u-x)) ↔ _
  simp only [add_sub_cancel_left]
  exact ⟨fun ⟨a,h⟩ ↦ ⟨a,a.2,by simpa only [mul_comm u] using h⟩,
    fun ⟨a,ha,h⟩ ↦ ⟨⟨a,ha⟩,by simpa only [mul_comm u] using h⟩⟩

theorem same_scalar_frame (E : Subfield K) [Fintype E] {x u y v : K} (hu : u≠0) :
    shareBlock (design E) ∞ (finiteFrame x u) (finiteFrame y v) ↔
      ∃ a∈E,∃ b∈E,y=x+u*a ∧ v=u*b := by
  obtain ⟨B,hB,hi,hm⟩ := scale_pencil_block E x u hu
  have hx := (hm x).mpr ⟨0,E.zero_mem,by simp⟩
  have hx' := (hm (x+u)).mpr ⟨1,E.one_mem,by simp⟩
  constructor
  · rintro ⟨C,hC,ci,cx,cu,cy,cv⟩
    have eq := pencil_unique E (show x≠x+u by simpa using hu) hC hB ci cx cu hi hx hx'
    subst C
    obtain ⟨a,ha,ea⟩ := (hm y).mp cy
    obtain ⟨b,hb,eb⟩ := (hm (y+v)).mp cv
    exact ⟨a,ha,b-a,E.sub_mem hb ha,ea,by linear_combination eb-ea⟩
  · rintro ⟨a,ha,b,hb,ey,ev⟩
    exact ⟨B,hB,hi,hx,hx',(hm _).mpr ⟨a,ha,ey⟩,(hm _).mpr ⟨a+b,E.add_mem ha hb,by rw [ey,ev];ring⟩⟩

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.shareBlock
#print axioms Erdos722.CompositumPencils.properFrame
#print axioms Erdos722.CompositumPencils.pencilStep
#print axioms Erdos722.CompositumPencils.finiteFrame
#print axioms Erdos722.CompositumPencils.proper_finite
#print axioms Erdos722.CompositumPencils.scale_pencil_block
#print axioms Erdos722.CompositumPencils.same_scalar_frame
