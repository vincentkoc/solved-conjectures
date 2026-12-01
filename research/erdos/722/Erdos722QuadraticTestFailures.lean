import Erdos722PrescribedQuadraticCircleRecognition
import Erdos722TransitiveCircleTests

/-! One fixed certificate detects a global failure after every projective
change of source coordinates. -/
universe v
namespace Erdos722.CircleTestDistance
open Finset Matrix OnePoint SublinePencils OffPencil ErasedDirections QuadraticCircleRigidity
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

theorem fixed_certificate (q : ℕ) (order : Fintype.card E=q) (large : 2<q) (square : Fintype.card K=q^2) :
    ∃ A⊆design E,A.card=2*q+4 ∧ ∀ {L : Type v} [Field L] [DecidableEq L] [Fintype L]
      (F : Subfield L) [Fintype F] (u : OnePoint K ↪ OnePoint L),
      (∀ B∈A,B.map u∈design F) → ∀ B∈design E,B.map u∈design F := by
  obtain ⟨_,_,count,U,sub,_,_,_,all⟩ := prescribed_circle_tests.{v} E q order large square ∞
  have pos : 0<q^2*(q-1) := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (count ▸ pos)
  obtain ⟨size,_,test⟩ := all B hB
  refine ⟨insert B U,insert_subset (mem_filter.mp hB).1 (fun C hC ↦ (mem_filter.mp (sub hC)).1),size,?_⟩
  intro L _ _ _ F _ u
  exact ((test F).1 u).mp

variable {L : Type v} [Field L] [DecidableEq L] [Fintype L] (F : Subfield L) [Fintype F]

noncomputable def failed (u : OnePoint K ↪ OnePoint L) :=
  (design E).filter (fun B ↦ B.map u∉design F)

theorem hits_every_translate {A : Finset (Finset (OnePoint K))} (sub : A⊆design E)
    (test : ∀ u : OnePoint K ↪ OnePoint L,(∀ B∈A,B.map u∈design F) → ∀ B∈design E,B.map u∈design F)
    (u : OnePoint K ↪ OnePoint L) (bad : (failed E F u).Nonempty) (g : GL (Fin 2) K) :
    ¬Disjoint (A.image (move g)) (failed E F u) := by
  classical
  intro dis
  let w := (MulAction.toPerm g).toEmbedding.trans u
  have eq (B : Finset (OnePoint K)) : B.map w=(move g B).map u := by simp only [w,move,Finset.map_map]
  have good : ∀ B∈A,B.map w∈design F := by
    intro B hb
    rw [eq]
    by_contra h
    exact disjoint_left.mp dis (mem_image_of_mem _ hb) (mem_filter.mpr ⟨moved_member E g B (sub hb),h⟩)
  obtain ⟨B,hB⟩ := bad
  obtain ⟨hb,miss⟩ := mem_filter.mp hB
  have ok := test w good _ (moved_member E g⁻¹ B hb)
  rw [eq,show move g (move g⁻¹ B)=B by simpa only [inv_inv] using move_cancel g⁻¹ B] at ok
  exact miss ok

theorem quadratic_failure_bound (q : ℕ) (order : Fintype.card E=q) (large : 2<q) (square : Fintype.card K=q^2)
    (u : OnePoint K ↪ OnePoint L) (bad : (failed E F u).Nonempty) :
    q*(q^2+1)≤(2*q+4)*(failed E F u).card := by
  classical
  obtain ⟨A,sub,size,test⟩ := fixed_certificate.{v} E q order large square
  have hit := hits_every_translate E F sub (test F) u bad
  have sizeD := (prescribed_circle_tests.{v} E q order large square ∞).2.1
  rw [←sizeD,←size]
  apply hit_orbit _ move (circle_balance E) sub (filter_subset ..)
  intro g
  obtain ⟨z,hz,miss⟩ := not_disjoint_iff.mp (hit g)
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hz
  exact card_pos.mpr ⟨B,mem_filter.mpr ⟨hB,miss⟩⟩

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.fixed_certificate
#print axioms Erdos722.CircleTestDistance.failed
#print axioms Erdos722.CircleTestDistance.hits_every_translate
#print axioms Erdos722.CircleTestDistance.quadratic_failure_bound
