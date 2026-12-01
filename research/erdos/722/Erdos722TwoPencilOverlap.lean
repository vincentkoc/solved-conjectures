import Erdos722PrescribedPencilOmissions

/-! The two erased classes each remove one shared block. Their
intersection pattern determines the number of distinct tests. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

theorem shared_after_erasure (a b : GL (Fin 2) K) (d e : K)
    (poles : a • (∞ : OnePoint K)≠b • ∞) (hd : d≠0) (he : e≠0)
    (B D : Finset (OnePoint K)) (hB : B∈lossesAt E a d) (sB : b • ∞∈B)
    (hD : D∈lossesAt E b e) (tD : a • ∞∈D) :
    testsAt E a d ∩ testsAt E b e=(poleBlocks E (a • ∞) ∩ poleBlocks E (b • ∞))\{B,D} := by
  have ul := loss_through_point E a d hd _ poles
  have ur := loss_through_point E b e he _ poles.symm
  ext A
  rw [mem_inter,chart_membership,chart_membership,mem_sdiff,mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨ap,an⟩,⟨aq,bn⟩⟩
    exact ⟨⟨ap,aq⟩,fun h ↦ h.elim (fun eq ↦ an (eq ▸ hB)) (fun eq ↦ bn (eq ▸ hD))⟩
  · rintro ⟨⟨ap,aq⟩,out⟩
    exact ⟨⟨ap,fun h ↦ out (Or.inl (ul.unique ⟨h,(mem_filter.mp aq).2⟩ ⟨hB,sB⟩))⟩,
      ⟨aq,fun h ↦ out (Or.inr (ur.unique ⟨h,(mem_filter.mp ap).2⟩ ⟨hD,tD⟩))⟩⟩

theorem distinct_tests_of_losses (sk : Fintype.card K=16) (se : Nat.card E=4)
    (a b : GL (Fin 2) K) (d e : K) (poles : a • (∞ : OnePoint K)≠b • ∞) (hd : d≠0) (he : e≠0)
    (B D : Finset (OnePoint K)) (hB : B∈lossesAt E a d) (sB : b • ∞∈B)
    (hD : D∈lossesAt E b e) (tD : a • ∞∈D) :
    (testsAt E a d ∪ testsAt E b e).card=if B=D then 28 else 29 := by
  let C := poleBlocks E (a • ∞) ∩ poleBlocks E (b • ∞)
  have cc := common_pencil_count E _ _ poles
  rw [se,sk] at cc
  have c5 : C.card=5 := by change C.card*3=15 at cc;omega
  have l := ((partition_at E a d B).2.mp hB).1
  have r := ((partition_at E b e D).2.mp hD).1
  have bc : B∈C := mem_inter.mpr ⟨l,mem_filter.mpr ⟨(mem_filter.mp l).1,sB⟩⟩
  have dc : D∈C := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp r).1,tD⟩,r⟩
  have sub : {B,D}⊆C := insert_subset bc (singleton_subset_iff.mpr dc)
  have size (g : GL (Fin 2) K) (v : K) (hv : v≠0) : (testsAt E g v).card=16 := by
    rw [test_count_at]
    have om := omitted_count E v hv
    have both := tests_and_omissions E v
    rw [sk,se] at om both
    change ((tested E v).card+(omitted E v).card)*6=120 at both
    omega
  have tot := card_union_add_card_inter (testsAt E a d) (testsAt E b e)
  rw [shared_after_erasure E a b d e poles hd he B D hB sB hD tD,card_sdiff_of_subset sub,
    c5,size a d hd,size b e he] at tot
  by_cases eq : B=D <;> simp [eq] at tot ⊢ <;> omega

#print axioms shared_after_erasure
#print axioms distinct_tests_of_losses
end Erdos722.ErasedDirections
