import Green19AlignedHoleCosets

/-! An intrinsic coset criterion for equality in the open-wedge count. -/

open Green19TripartiteHoleClosure Green19AlignedHoleCosets

namespace Green19CosetCharacterization

variable {G : Type*} [AddCommGroup G]

def CosetBlocks (B : G → G → Prop) : Prop :=
  ∀ a b, B a b → ∃ H : AddSubgroup G,
    (∀ x, B x b ↔ x-a∈H) ∧ (∀ y, B a y ↔ y-b∈H) ∧
    (∀ x y, x-a∈H → (B x y ↔ y-b∈H)) ∧
    (∀ z x, z-(a+b)∈H → (rowEdge B x z ↔ x-a∈H))

theorem of_closed {B : G → G → Prop} (h : Closed B) : CosetBlocks B :=
  fun _ _ p => ⟨subgroup h p,col_iff h p,row_iff h p,(fun _ _ hx => rows_of_coset h p hx _),(fun _ _ hz => symbols_of_coset h p hz _)⟩

theorem edges {B : G → G → Prop} (h : CosetBlocks B) {x y : G} (p : B x y) (z : G) :
    rowEdge B x z ↔ colEdge B y z := by
  obtain ⟨H,hc,hr,_⟩ := h x y p
  rw [rowEdge,colEdge,hr,hc,show z-x-y=z-y-x by abel]

theorem of_blocks {B : G → G → Prop} (h : CosetBlocks B) : Closed B := by
  intro x y z
  refine ⟨fun p => (edges h p z).1,fun p => (edges h p z).2,?_⟩
  intro r c
  obtain ⟨H,hc,hr,hxy,hs⟩ := h (z-y) y c
  have zero : z-((z-y)+y)∈H := by simp
  exact (hc x).2 ((hs z x zero).1 r)

theorem iff_closed (B : G → G → Prop) : CosetBlocks B ↔ Closed B := ⟨of_blocks,of_closed⟩

end Green19CosetCharacterization
