import Erdos722ExactSharedCirclePencil
import Erdos722QuadraticCircleCounts

/-! The exact number of blocks shared by the two circle designs is the
replication number at the common affine point at infinity. -/
namespace Erdos722.OvoidSections
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem common_star_count (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1)) :
    ((design (classicalNorm (K:=K))) ∩ design (titsNorm (iterateFrobenius K 2 (m+1)))).card=
      Fintype.card K*(Fintype.card K+1) := by
  classical
  let D := design (classicalNorm (K:=K))
  let T := design (titsNorm (iterateFrobenius K 2 (m+1)))
  have eq : D∩T=D.filter (fun B ↦ none∈B) := by
    ext B
    rw [mem_inter,mem_filter]
    exact common_circle_iff m hm ord B
  change (D∩T).card=_
  rw [eq]
  let q := Fintype.card K
  have hd : D.IsBlockDesign (2+1) (q+1) := companion_design _ (tits_field_power m ord)
  have size : Fintype.card (Label K)=q^2+1 := by simp [Label,q,pow_two]
  exact (OffPencil.quadratic_design_counts Fintype.one_lt_card size D hd (none : Label K)).2.1

#print axioms common_star_count
end Erdos722.OvoidSections
