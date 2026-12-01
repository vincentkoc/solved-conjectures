import Erdos722FifteenDistinctGridTests
import Erdos722SparseEmbeddingCriterion

/-! Every prescribed triple of common blocks can be the overlap of a
fifteen-block recognition family at the two specified source poles. -/
namespace Erdos722.TransversalGrids
open Finset Matrix OnePoint SublinePencils SublineEmbeddings ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

theorem tested_grid_union (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (se : Fintype.card E=4) (a b : GL (Fin 2) K) (o u v x y z : K)
    (first : Function.Bijective (point E o u v)) (second : Function.Bijective (point E x y z)) (f : OnePoint K ↪ OnePoint L) :
    (∀ B∈gridAt E a o u v ∪ gridAt E b x y z,B.map f∈design F) ↔ mapsPencil E F f (a • ∞) ∧ mapsPencil E F f (b • ∞) := by
  rw [←pointed_grid_iff E F se a o u v first,←pointed_grid_iff E F se b x y z second]
  exact ⟨fun h ↦ ⟨fun B hb ↦ h B (mem_union_left _ hb),fun B hb ↦ h B (mem_union_right _ hb)⟩,
    fun ⟨left,right⟩ B hb ↦ (mem_union.mp hb).elim (left B) (right B)⟩

theorem fifteen_test_recognition {n : ℕ} (even : 2∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        Nat.card E=4 ∧ Nat.card F=4 ∧
      (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ a b : GL (Fin 2) K,a • (∞ : OnePoint K)≠b • ∞ → ∀ T⊆poleBlocks E (a • ∞) ∩ poleBlocks E (b • ∞),T.card=3 →
        ∃ U V : Finset (Finset (OnePoint K)),U⊆poleBlocks E (a • ∞) ∧ V⊆poleBlocks E (b • ∞) ∧
          U.card=9 ∧ V.card=9 ∧ U∩V=T ∧ (U∪V).card=15 ∧
          (∀ f : OnePoint K ↪ OnePoint L,(∀ B∈U∪V,B.map f∈design F) ↔ ∀ B∈design E,B.map f∈design F) ∧
          Nat.card {f : OnePoint K ↪ OnePoint L // ∀ B∈U∪V,B.map f∈design F}=
            (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) := by
  obtain ⟨E,F,se,sf,de,df,law⟩ := five_block_embedding_family even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ec : Fintype.card E=4 := by simpa only [Nat.card_eq_fintype_card] using se
  have ep : E≠⊤ := by
    intro eq
    have size := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [Nat.card_eq_fintype_card (α:=K),sk,←eq,se] at size
    contradiction
  have many : 2<Fintype.card E := by omega
  refine ⟨E,F,se,sf,de,df,?_⟩
  intro a b poles T sub hT
  obtain ⟨o,u,v,x,y,z,first,second,inter,size⟩ := prescribed_fifteen E sk ec a b poles T hT sub
  have tests := tested_grid_union E F ec a b o u v x y z first second
  refine ⟨_,_,chart_grid_in_pencil E a o u v first.1,chart_grid_in_pencil E b x y z second.1,
    by rw [moved_grid_size E a o u v first.1,ec],by rw [moved_grid_size E b x y z second.1,ec],inter,size,?_,?_⟩
  · intro f
    have comp := (test_union E F a b 1 1 f).symm.trans
      (and_congr (chart_test_iff E F ep many a 1 one_ne_zero f) (chart_test_iff E F ep many b 1 one_ne_zero f))
    exact ((tests f).trans comp.symm).trans (sparse_embedding_iff E F ep many a b 1 1 one_ne_zero one_ne_zero poles f)
  · exact (Nat.card_congr (Equiv.subtypeEquivRight tests)).trans (law _ _ poles).1

#print axioms tested_grid_union
#print axioms fifteen_test_recognition
end Erdos722.TransversalGrids
