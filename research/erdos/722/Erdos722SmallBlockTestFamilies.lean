import Erdos722TwentyEightOrNineTests
import Erdos722SixteenTestsPerPencil

/-! A flat list of distinct source blocks suffices for rectangular
embedding recognition. Both sizes occur at every ordered pair of poles. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

theorem test_individual_blocks (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (a : GL (Fin 2) K) (d : K) (u : OnePoint K ↪ OnePoint L) :
    chartTest E F a d u ↔ ∀ B∈testsAt E a d,B.map u∈design F := by
  constructor
  · intro h B hb
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
    obtain ⟨cm,ci,cv⟩ := mem_filter.mp hC
    simpa only [move,Finset.map_map] using h C cm ci cv
  · intro h B dm hi vis
    have hm : move a B∈testsAt E a d := mem_image.mpr ⟨B,mem_filter.mpr ⟨dm,hi,vis⟩,rfl⟩
    simpa only [move,Finset.map_map] using h _ hm

theorem test_union (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (a b : GL (Fin 2) K) (d e : K) (u : OnePoint K ↪ OnePoint L) :
    chartTest E F a d u ∧ chartTest E F b e u ↔
      ∀ B∈testsAt E a d ∪ testsAt E b e,B.map u∈design F := by
  rw [test_individual_blocks,test_individual_blocks]
  constructor
  · rintro ⟨h,k⟩ B hb
    exact (mem_union.mp hb).elim (h B) (k B)
  · intro h
    exact ⟨fun B hb ↦ h B (mem_union_left _ hb),fun B hb ↦ h B (mem_union_right _ hb)⟩

theorem prescribed_binary_test_families [CharP K 2] [CharP L 2] {n : ℕ}
    (even : 2∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        Nat.card E=4 ∧ Nat.card F=4 ∧
      (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ (a b : GL (Fin 2) K),a • (∞ : OnePoint K)≠b • ∞ → ∀ d : K,d≠0 →
        (∀ N : ℕ,(∃ e : K,e≠0 ∧ (testsAt E a d ∪ testsAt E b e).card=N) ↔ N=28 ∨ N=29) ∧
        ∀ e : K,e≠0 → Nat.card {u : OnePoint K ↪ OnePoint L //
          ∀ B∈testsAt E a d ∪ testsAt E b e,B.map u∈design F}=
          (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) := by
  obtain ⟨E,F,se,sf,de,df,_,counts⟩ := binary_erased_tests even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  refine ⟨E,F,se,sf,de,df,?_⟩
  intro a b poles d hd
  refine ⟨binary_test_spectrum E sk se a b poles d hd,?_⟩
  intro e he
  exact (Nat.card_congr (Equiv.subtypeEquivRight (fun u ↦ (test_union E F a b d e u).symm))).trans
    (counts a b d e poles hd he)

#print axioms test_individual_blocks
#print axioms test_union
#print axioms prescribed_binary_test_families
end Erdos722.ErasedDirections
