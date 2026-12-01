import Erdos722TwoPencilOverlap

/-! With the first puncture and its erased direction prescribed, the
second direction can realize either possible number of distinct tests. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

theorem binary_test_spectrum (sk : Fintype.card K=16) (se : Nat.card E=4)
    (a b : GL (Fin 2) K) (poles : a • (∞ : OnePoint K)≠b • ∞) (d : K) (hd : d≠0) (N : ℕ) :
    (∃ e : K,e≠0 ∧ (testsAt E a d ∪ testsAt E b e).card=N) ↔ N=28 ∨ N=29 := by
  obtain ⟨B,⟨hB,sB⟩,_⟩ := loss_through_point E a d hd _ poles
  have hb := ((partition_at E a d B).2.mp hB).1
  have qb : B∈poleBlocks E (b • ∞) := mem_filter.mpr ⟨(mem_filter.mp hb).1,sB⟩
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨D,⟨hD,tD⟩,_⟩ := loss_through_point E b e he _ poles.symm
    rw [distinct_tests_of_losses E sk se a b d e poles hd he B D hB sB hD tD]
    split <;> simp
  · rintro (rfl|rfl)
    · obtain ⟨e,he,h⟩ := loss_prescribed E b B qb
      exact ⟨e,he,by simpa using
        distinct_tests_of_losses E sk se a b d e poles hd he B B hB sB h (mem_filter.mp hb).2⟩
    · let C := poleBlocks E (a • ∞) ∩ poleBlocks E (b • ∞)
      have cc := common_pencil_count E _ _ poles
      rw [sk,se] at cc
      have many : 1<C.card := by change C.card*3=15 at cc;omega
      obtain ⟨U,V,hU,hV,ne⟩ := one_lt_card_iff.mp many
      obtain ⟨D,hD,bd⟩ : ∃ D∈C,B≠D := by
        by_cases eq : B=U
        · exact ⟨V,hV,eq ▸ ne⟩
        · exact ⟨U,hU,eq⟩
      obtain ⟨atA,atB⟩ := mem_inter.mp hD
      obtain ⟨e,he,loss⟩ := loss_prescribed E b D atB
      exact ⟨e,he,by simpa only [if_neg bd] using
        distinct_tests_of_losses E sk se a b d e poles hd he B D hB sB loss (mem_filter.mp atA).2⟩

#print axioms binary_test_spectrum
end Erdos722.ErasedDirections
