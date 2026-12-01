import Erdos722FifteenBlockRecognition

/-! The two points are prescribed on the unlabelled projective line.
All ten choices of three shared blocks are available. -/
namespace Erdos722.TransversalGrids
open Finset Matrix OnePoint SublinePencils SublineEmbeddings ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

theorem prescribed_fifteen_block_families {n : ℕ} (even : 2∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t s : OnePoint K,t≠s → let common := poleBlocks E t ∩ poleBlocks E s
        (common.powersetCard 3).card=10 ∧ ∀ T∈common.powersetCard 3,
          ∃ U⊆poleBlocks E t,∃ V⊆poleBlocks E s,U.card=9 ∧ V.card=9 ∧ U∩V=T ∧ (U∪V).card=15 ∧
          (∀ f : OnePoint K ↪ OnePoint L,(∀ B∈U∪V,B.map f∈design F) ↔ ∀ B∈design E,B.map f∈design F) ∧
          Nat.card {f : OnePoint K ↪ OnePoint L // ∀ B∈U∪V,B.map f∈design F}=
            (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) := by
  obtain ⟨E,F,se,_,de,df,full⟩ := fifteen_test_recognition even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  refine ⟨E,F,de,df,?_⟩
  intro t s ne
  obtain ⟨c,ct,cs⟩ := third_of_card (V:=OnePoint K) (by rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,sk];decide) t s
  obtain ⟨a,ha,_,_⟩ := Sublines.exists_frame ne ct.symm cs.symm
  obtain ⟨b,hb,_,_⟩ := Sublines.exists_frame ne.symm cs.symm ct.symm
  have count := common_pencil_count E t s ne
  rw [se,sk] at count
  change (poleBlocks E t ∩ poleBlocks E s).card*3=15 at count
  constructor
  · rw [card_powersetCard,show (poleBlocks E t ∩ poleBlocks E s).card=5 by omega];decide
  · intro T hT
    have points : a • (∞ : OnePoint K)≠b • ∞ := by rwa [ha,hb]
    have pass := full a b points T
    rw [ha,hb] at pass
    obtain ⟨U,V,us,vs,size⟩ := pass (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2
    exact ⟨U,us,V,vs,size⟩

#print axioms prescribed_fifteen_block_families
end Erdos722.TransversalGrids
