import Erdos722SubfieldRangeFactorization
import Erdos722EmbeddingPencilOrders
import Erdos722TwoPencilRigidity

/-! A normalized embedding passing the two local tests is the point map
of a field homomorphism. The proper source subfields may be different. -/
namespace Erdos722.SublineEmbeddings
open OnePoint SublinePencils HoleGeometry
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem normalized_embedding_rigidity
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞) (hz : u (↑(0:K))=↑(0:L))
    (ho : u (↑(1:K))=↑(1:L)) (hu : mapsPencil E F u ∞) (hv : mapsPencil G H u (↑(0:K))) :
    ∃ f : K →+* L,u=fieldEmbedding f := by
  classical
  have ef := pencil_orders E F hu
  have gh := pencil_orders G H hv
  obtain ⟨c,c0,c1⟩ := third_of_card ec 0 1
  obtain ⟨d,d0,d1⟩ := third_of_card gc 0 1
  have fc : 2<Fintype.card F := by simpa only [←Nat.card_eq_fintype_card,←ef] using ec
  have hc : 2<Fintype.card H := by simpa only [←Nat.card_eq_fintype_card,←gh] using gc
  obtain ⟨s,s0,s1⟩ := third_of_card fc 0 1
  obtain ⟨t,t0,t1⟩ := third_of_card hc 0 1
  obtain ⟨S,hs⟩ := normalized_range_subfield E G F H s s0 s1 t t0 t1 u hi hz ho hu hv
  obtain ⟨f,v,rfl⟩ := factor_subfield_range u hi S hs
  have vi : v ∞=∞ := (fieldEmbedding f).injective hi
  have vz : v (↑(0:K))=↑(0:K) := (fieldEmbedding f).injective
    (hz.trans (congrArg OnePoint.some (map_zero f)).symm)
  have vo : v (↑(1:K))=↑(1:K) := (fieldEmbedding f).injective
    (ho.trans (congrArg OnePoint.some (map_one f)).symm)
  obtain ⟨e,he⟩ := normalized_pencil_pair E G ep gp c c0 c1 d d0 d1 vi vz vo
    ((lift_pencil_iff E F ef f v ∞).mp hu) ((lift_pencil_iff G H gh f v (↑(0:K))).mp hv)
  refine ⟨f.comp e.toRingHom,Function.Embedding.ext fun p ↦ ?_⟩
  rw [he]
  cases p <;> rfl

#print axioms normalized_embedding_rigidity
end Erdos722.SublineEmbeddings
