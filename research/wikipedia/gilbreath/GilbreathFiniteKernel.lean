import GilbreathBinaryEdge
import Mathlib.RingTheory.Finiteness.Cardinality

/-! The binary edge transform preserves and reflects finite binary kernels. -/
namespace Gilbreath.ColumnResidues

/-- A finite family of streams, closed under both binary sections, contains the stream. -/
def FiniteKernel (x : Stream) : Prop :=
  ∃ S : Set Stream, S.Finite ∧ x ∈ S ∧
    ∀ y ∈ S, sectionBit 0 y ∈ S ∧ sectionBit 1 y ∈ S

private theorem span_closed (S : Set Stream) (i : ℕ) (h : ∀ x ∈ S, sectionBit i x ∈ S)
    {x : Stream} (hx : x ∈ Submodule.span (ZMod 2) S) :
    sectionBit i x ∈ Submodule.span (ZMod 2) S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (h y hy)
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy => exact Submodule.smul_mem _ a hy

theorem edge_finite (x : Stream) (hx : FiniteKernel x) : FiniteKernel (edge x) := by
  obtain ⟨S,hS,hm,closed⟩ := hx
  let V := Submodule.span (ZMod 2) S
  have : FiniteDimensional (ZMod 2) V := FiniteDimensional.span_of_finite _ hS
  have : Finite V := Module.finite_of_finite (ZMod 2)
  refine ⟨edge '' (V : Set Stream), (Set.toFinite (V : Set Stream)).image edge,
    ⟨x,Submodule.subset_span hm,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have h0 := span_closed S 0 (fun z hz => (closed z hz).1) hy
  have h1 := span_closed S 1 (fun z hz => (closed z hz).2) hy
  exact ⟨⟨_,h0,(edge_even y).symm⟩,⟨_,V.add_mem h0 h1,(edge_odd y).symm⟩⟩

theorem edge_finite_iff (x : Stream) : FiniteKernel (edge x) ↔ FiniteKernel x := by
  refine ⟨fun hx => ?_,edge_finite x⟩
  simpa only [edge_involution] using edge_finite (edge x) hx

theorem interior_finite_iff (j : ℕ) :
    FiniteKernel (fun k => ((d k (j+1)/2 : ℕ) : ZMod 2)) ↔
      FiniteKernel (fun i => primeBits (i+j)) := by
  have eq : (fun k => ((d k (j+1)/2 : ℕ) : ZMod 2))=edge (fun i => primeBits (i+j)) := by
    funext k
    rw [(interior k j).2]
    simp only [edge,triangle_shift,Nat.zero_add]
  rw [eq,edge_finite_iff]

#print axioms Gilbreath.ColumnResidues.edge_finite_iff
#print axioms Gilbreath.ColumnResidues.interior_finite_iff
end Gilbreath.ColumnResidues
