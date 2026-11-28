import Erdos722FourFibreCube

/-! # Extending an affine flat in a binary cube by one point -/
namespace Erdos722.BinaryFlats
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

def Closed (C : Finset (Cube d)) : Prop :=
  ∀ x∈C, ∀ y∈C, ∀ z∈C, x+y+z∈C

theorem singleton_closed (a : Cube d) : Closed {a} := by
  intro x hx y hy z hz
  simp only [mem_singleton] at *
  subst x;subst y;subst z
  have twice : a+a=0 := by funext i;exact CharTwo.add_self_eq_zero _
  rw [twice,zero_add]

/-- Adjoin the translate by w. For an affine flat and an exterior point this
adds a disjoint parallel copy of the original flat. -/
def layers (C : Finset (Cube d)) (w : Cube d) := C ∪ C.image (·+w)

private theorem self_add (x : Cube d) : x+x=0 := funext fun _ => CharTwo.add_self_eq_zero _

private theorem layer_mem {C : Finset (Cube d)} {w z : Cube d} :
    z∈layers C w ↔ ∃ x∈C, ∃ e : ZMod 2, x+e • w=z := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact ⟨z,h,0,by simp⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨x,hx,1,by simp⟩
  · rintro ⟨x,hx,e,rfl⟩
    rcases (show ∀ e : ZMod 2, e=0 ∨ e=1 by decide) e with rfl | rfl
    · simpa only [layers,zero_smul,add_zero] using mem_union_left (C.image (·+w)) hx
    · simpa only [layers,one_smul] using mem_union_right C (mem_image_of_mem (·+w) hx)

theorem layers_closed {C : Finset (Cube d)} (law : Closed C) (w : Cube d) : Closed (layers C w) := by
  intro x hx y hy z hz
  obtain ⟨a,ha,e,rfl⟩ := layer_mem.mp hx
  obtain ⟨b,hb,f,rfl⟩ := layer_mem.mp hy
  obtain ⟨c,hc,g,rfl⟩ := layer_mem.mp hz
  exact layer_mem.mpr ⟨a+b+c,law a ha b hb c hc,e+f+g,by simp only [add_smul];abel⟩

def extend (C : Finset (Cube d)) (x : Cube d) :=
  if h : C.Nonempty then layers C (h.choose+x) else {x}

theorem extend_closed {C : Finset (Cube d)} (h : Closed C) (x : Cube d) : Closed (extend C x) := by
  unfold extend
  split
  · exact layers_closed h _
  · exact singleton_closed x

theorem subset_extend (C : Finset (Cube d)) (x : Cube d) : C⊆extend C x := by
  unfold extend
  split
  · exact subset_union_left
  · rename_i empty
    simp [Finset.not_nonempty_iff_eq_empty.mp empty]

theorem mem_extend (C : Finset (Cube d)) (x : Cube d) : x∈extend C x := by
  unfold extend
  split
  · rename_i nonempty
    exact mem_union_right _ (mem_image.mpr ⟨nonempty.choose,nonempty.choose_spec,by
      rw [←add_assoc,self_add,zero_add]⟩)
  · exact mem_singleton_self _

theorem extend_subset {C W : Finset (Cube d)} (h : C⊆W) (closed : Closed W) {x} (hx : x∈W) :
    extend C x⊆W := by
  unfold extend
  split
  · rename_i ne
    apply union_subset h
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [←add_assoc]
    exact closed z (h hz) ne.choose (h ne.choose_spec) x hx
  · exact singleton_subset_iff.mpr hx

theorem extend_card {C : Finset (Cube d)} (ne : C.Nonempty) (closed : Closed C)
    {x : Cube d} (outside : x∉C) : (extend C x).card=2*C.card := by
  rw [extend,dif_pos ne,layers,card_union_of_disjoint]
  · rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h),two_mul]
  · apply disjoint_left.mpr
    intro y hy hit
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
    have back := closed (z+(ne.choose+x)) hy z hz ne.choose ne.choose_spec
    have eq : (z+(ne.choose+x))+z+ne.choose=(z+z)+(ne.choose+ne.choose)+x := by abel
    rw [eq,self_add,self_add,zero_add,zero_add] at back
    exact outside back

#print axioms Closed
#print axioms singleton_closed
#print axioms layers
#print axioms layers_closed
#print axioms extend
#print axioms extend_closed
#print axioms subset_extend
#print axioms mem_extend
#print axioms extend_subset
#print axioms extend_card
end
end Erdos722.BinaryFlats
