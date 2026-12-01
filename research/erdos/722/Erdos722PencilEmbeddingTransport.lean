import Erdos722EmbeddedPencilImages
import Erdos722SublinePencilCovariance

/-! Independent source and target projectivities transport a prescribed
pencil and have the expected effect on the range of an embedding. -/
namespace Erdos722.SublineEmbeddings
open Matrix OnePoint SublinePencils
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

def changeCharts (a : GL (Fin 2) K) (u : OnePoint K ↪ OnePoint L) (b : GL (Fin 2) L) :=
  ((MulAction.toPerm a).toEmbedding.trans u).trans (MulAction.toPerm b).toEmbedding

theorem maps_changeCharts (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (a : GL (Fin 2) K) (u : OnePoint K ↪ OnePoint L) (b : GL (Fin 2) L)
    (t : OnePoint K) (hu : mapsPencil E F u (a • t)) :
    mapsPencil E F (changeCharts a u b) t := by
  intro B hB ht
  have ha := sends_projective E a t B hB ht
  have hm := hu _ ha ((Finset.mem_map' _).mpr ht)
  have hb := sends_projective F b (u (a • t)) _ hm ((Finset.mem_map' _).mpr ((Finset.mem_map' _).mpr ht))
  simpa only [Finset.map_map,changeCharts] using hb

omit [Fintype K] [Fintype L] in
theorem range_changeCharts (a : GL (Fin 2) K) (u : OnePoint K ↪ OnePoint L) (b : GL (Fin 2) L)
    (x : OnePoint L) : b • x∈Set.range (changeCharts a u b) ↔ x∈Set.range u := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨a • z,MulAction.injective b hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨a⁻¹ • z,by change b • u (a • a⁻¹ • z)=_; rw [smul_inv_smul]⟩

#print axioms changeCharts
#print axioms maps_changeCharts
#print axioms range_changeCharts
end Erdos722.SublineEmbeddings
