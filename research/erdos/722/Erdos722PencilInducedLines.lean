import Erdos722AffinePencilBlocks
import Erdos722BinaryHoleAutomorphisms
import Erdos722SubfieldLineAdditivity

/-! The actual design blocks at infinity recover all affine lines. Equality
of one source block with its target is forced by Steiner triple uniqueness. -/
namespace Erdos722.SublinePencils
open OnePoint Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem pencil_induces_lines (E : Subfield K) [Fintype E] {u : Equiv.Perm (OnePoint K)}
    (hi : u ∞=∞) (hu : sendsPencil E u ∞) : preservesLines E (affinePart u hi) := by
  classical
  let f := affinePart u hi
  have up (a : K) : u (↑a : OnePoint K)=↑(f a) := affinePart_apply u hi a
  intro x y z
  by_cases hxy : x=y
  · subst y
    simp [line,axis,f.injective.eq_iff, f]
  obtain ⟨A,hA,ai,am⟩ := affine_block E hxy
  obtain ⟨B,hB,bi,bm⟩ := affine_block E (f.injective.ne hxy)
  have im (p : OnePoint K) : u p∈A.map u.toEmbedding ↔ p∈A := mem_map' _
  have memx : x∈line E x y := ⟨0,by simp⟩
  have memy : y∈line E x y := ⟨1,by simp⟩
  have memfx : f x∈line E (f x) (f y) := ⟨0,by simp⟩
  have memfy : f y∈line E (f x) (f y) := ⟨1,by simp⟩
  have eq := pencil_unique E (f.injective.ne hxy) (hu A hA ai) hB (hi ▸ (im ∞).mpr ai)
    (up x ▸ (im (↑x)).mpr ((am x).mpr memx)) (up y ▸ (im (↑y)).mpr ((am y).mpr memy))
    bi ((bm _).mpr memfx) ((bm _).mpr memfy)
  exact (am z).symm.trans ((im (↑z)).symm.trans (by rw [eq,up];exact bm _))

noncomputable def pencilAddEquiv (E : Subfield K) [Fintype E] (hE : E≠⊤)
    (c : E) (hc : c≠0) (h₁ : c≠1) (u : Equiv.Perm (OnePoint K)) (hi : u ∞=∞)
    (hz : u (↑(0:K))=↑(0:K)) (hu : sendsPencil E u ∞) : K ≃+ K where
  toEquiv := affinePart u hi
  map_add' := normalized_add hE c hc h₁ (pencil_induces_lines E hi hu)
    (coe_eq_coe.mp ((affinePart_apply u hi 0).symm.trans hz))

#print axioms pencil_induces_lines
#print axioms pencilAddEquiv
end Erdos722.SublinePencils
