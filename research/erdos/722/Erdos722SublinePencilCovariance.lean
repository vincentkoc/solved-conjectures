import Erdos722AffinePencilBlocks
import Erdos722SublineUniquenessDegree
import Erdos722SemilinearHoleMaps

/-! Local pencils are covariant under projectivities and field automorphisms.
The point tested by a composition is transported after its first factor. -/
namespace Erdos722.SublinePencils
open Matrix OnePoint Finset HoleGeometry TwoPunctures
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem sends_trans {E : Subfield K} [Fintype E] {u v : Equiv.Perm (OnePoint K)}
    {t : OnePoint K} (hu : sendsPencil E u t) (hv : sendsPencil E v (u t)) :
    sendsPencil E (u.trans v) t := by
  intro B hB ht
  have hh := hv _ (hu B hB ht) ((mem_map' _).mpr ht)
  rw [Finset.map_map] at hh
  exact hh

theorem sends_projective (E : Subfield K) [Fintype E] (g : GL (Fin 2) K) (t : OnePoint K) :
    sendsPencil E (MulAction.toPerm g) t := by
  intro B hB _
  obtain ⟨⟨S,h,mem⟩,card⟩ := (supports_of_order E.subtype B).mp hB
  apply (supports_of_order E.subtype _).mpr
  refine ⟨⟨S,g*h,fun p ↦ ?_⟩,by simpa only [card_map] using card⟩
  rw [mul_smul]
  exact (mem_move g B (h • p)).trans (mem p)

theorem sends_field (E : Subfield K) [Fintype E] (e : K ≃+* K) (t : OnePoint K) :
    sendsPencil E (fieldLift e) t := by
  intro B hB _
  obtain ⟨⟨S,h,mem⟩,card⟩ := (supports_of_order E.subtype B).mp hB
  apply (supports_of_order E.subtype _).mpr
  refine ⟨⟨S.map e.toRingHom,h.map e.toRingHom,?_⟩,by simpa only [card_map] using card⟩
  intro p
  obtain ⟨x,rfl⟩ := (fieldLift e).surjective p
  rw [←fieldLift_smul]
  refine (mem_map' _).trans ((mem x).trans ?_)
  cases x with
  | infty => exact Iff.rfl
  | coe x =>
    change x∈S ↔ e x∈S.map e.toRingHom
    exact ⟨fun hx ↦ ⟨x,hx,rfl⟩,fun ⟨y,hy,eq⟩ ↦ e.injective eq ▸ hy⟩

#print axioms sends_trans
#print axioms sends_projective
#print axioms sends_field
end Erdos722.SublinePencils
