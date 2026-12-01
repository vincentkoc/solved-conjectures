import Mathlib

/-! The three incidences of a missing corner in row, column, and sum coordinates. -/

namespace Green19TripartiteHoleClosure

variable {G : Type*} [AddCommGroup G]

def rowEdge (B : G → G → Prop) (x z : G) : Prop := B x (z-x)

def colEdge (B : G → G → Prop) (y z : G) : Prop := B (z-y) y

/-- Each pair of incident holes in distinct coordinate planes completes its triangle. -/
def Closed (B : G → G → Prop) : Prop :=
  ∀ x y z, (B x y → rowEdge B x z → colEdge B y z) ∧
    (B x y → colEdge B y z → rowEdge B x z) ∧
    (rowEdge B x z → colEdge B y z → B x y)

theorem common_symbol {B : G → G → Prop} (h : Closed B) {a b : G} (hab : B a b) (z : G) :
    rowEdge B a z ↔ colEdge B b z :=
  ⟨(h a b z).1 hab,(h a b z).2.1 hab⟩

theorem rectangle {B : G → G → Prop} (h : Closed B) {a b x y : G}
    (hab : B a b) (hxb : B x b) (hay : B a y) : B x y := by
  let z := a+b
  have r : rowEdge B a z := by simpa [rowEdge,z] using hab
  have c : colEdge B b z := by simpa [colEdge,z] using hab
  exact (h x y z).2.2 ((common_symbol h hxb z).2 c) ((common_symbol h hay z).1 r)

theorem same_row {B : G → G → Prop} (h : Closed B) {a x b : G}
    (hab : B a b) (hxb : B x b) (y : G) : B a y ↔ B x y :=
  ⟨rectangle h hab hxb,rectangle h hxb hab⟩

theorem same_col {B : G → G → Prop} (h : Closed B) {a b y : G}
    (hab : B a b) (hay : B a y) (x : G) : B x b ↔ B x y :=
  ⟨fun hxb => rectangle h hab hxb hay,fun hxy => rectangle h hay hxy hab⟩

theorem aligned {B : G → G → Prop} (h : Closed B) {a b : G} (hab : B a b) (t : G) :
    B a (b+t) ↔ B (a+t) b := by
  have v := common_symbol h hab (a+b+t)
  simpa only [rowEdge,colEdge,show a+b+t-a=b+t by abel,show a+b+t-b=a+t by abel] using v

theorem row_translation {B : G → G → Prop} (h : Closed B) {a b t : G}
    (hab : B a b) (ht : B a (b+t)) (u : G) : B a (b+u) ↔ B a (b+(u-t)) := by
  have hx := (aligned h hab t).1 ht
  have translate := (common_symbol h hab (a+b+u)).trans (common_symbol h hx (a+b+u)).symm
  have tr : B a (b+u) ↔ B (a+t) (b+(u-t)) := by
    simpa only [rowEdge,show a+b+u-a=b+u by abel,
      show a+b+u-(a+t)=b+(u-t) by abel] using translate
  exact tr.trans (same_row h hab hx _).symm

end Green19TripartiteHoleClosure
