import Erdos722FibreAgreementLoci

/-! # A nonidentity fibre translation affects almost all base blocks -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section

/-- Every block contained in C consumes four of its triples, with no repetitions. -/
theorem contained_blocks {I : Type*} [DecidableEq I] {H : Finset (Finset I)}
    (design : H.IsBlockDesign 3 4) (C : Finset I) :
    (H.filter (·⊆C)).card ≤ C.card.choose 3 / 4 := by
  let A := H.filter (·⊆C)
  have sub : A.biUnion (fun B => B.powersetCard 3) ⊆ C.powersetCard 3 := by
    intro T h
    obtain ⟨B,hB,hT⟩ := mem_biUnion.mp h
    exact powersetCard_mono (mem_filter.mp hB).2 hT
  have dis : (A : Set (Finset I)).PairwiseDisjoint (fun B => B.powersetCard 3) := by
    intro B hb D hd ne
    apply disjoint_left.mpr
    intro T hB hD
    have unique := design.2 T (mem_powersetCard.mp hB).2
    exact ne (unique.unique ⟨(mem_filter.mp hb).1,(mem_powersetCard.mp hB).1⟩
      ⟨(mem_filter.mp hd).1,(mem_powersetCard.mp hD).1⟩)
  have four (B : Finset I) (h : B∈A) : (B.powersetCard 3).card=4 := by
    rw [card_powersetCard,design.1 B (mem_filter.mp h).1]
    decide
  have bound := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl four,sum_const,nsmul_eq_mul,card_powersetCard] at bound
  exact (Nat.le_div_iff_mul_le (by decide)).mpr bound

attribute [local instance] cubeOrder cubeDec

def zeroSites {d : ℕ} (t : Cube d → Fibre) := univ.filter fun x => t x=0

def affectedBlocks {d : ℕ} (t : Cube d → Fibre) := (cubeRule d).blocks.filter fun B => ¬B⊆zeroSites t

/-- A surviving translation of a completion acts nontrivially on at least the
difference of the block numbers for the entire base and a hyperplane. -/
theorem affected_lower {d : ℕ} {M : Matching (Cube d)} {P : Rule (Cube d × Fibre)}
    (src : Compatible (cubeRule d) M P) (t : Cube d → Fibre) (nonzero : t≠0)
    (aut : (pointForm 1 1 t).finsetCongr.finsetCongr P.blocks=P.blocks) :
    blockNumber (2^d)-blockNumber (2^d/2) ≤ (affectedBlocks t).card := by
  have id : (pointForm (1 : Perm (Cube d)) 1 (0 : Cube d → Fibre))=1 := by
    apply Equiv.ext
    rintro ⟨i,x⟩
    change (i,move 1 x+0)=(i,x)
    rw [move_one,add_zero]
  have trivialMap : (pointForm (1 : Perm (Cube d)) 1 (0 : Cube d → Fibre)).finsetCongr.finsetCongr P.blocks=P.blocks := by
    rw [id]
    change (Equiv.refl _).finsetCongr.finsetCongr P.blocks=P.blocks
    rw [Equiv.finsetCongr_refl,Equiv.finsetCongr_refl,Equiv.refl_apply]
  have closed (x) (hx : x∈zeroSites t) (y) (hy : y∈zeroSites t) (z) (hz : z∈zeroSites t) :
      x+y+z∈zeroSites t := by
    exact mem_filter.mpr ⟨mem_univ _,agreement_closed src t 0 aut trivialMap
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2⟩
  have proper : zeroSites t≠univ := by
    intro eq
    apply nonzero
    exact funext fun x => (mem_filter.mp (show x∈zeroSites t by rw [eq];exact mem_univ _)).2
  have half := closed_cube_half (zeroSites t) closed proper
  have le : (zeroSites t).card≤2^d/2 := by omega
  have size := contained_blocks (cubeRule d).isBlockDesign (zeroSites t)
  have maxb := size.trans (Nat.div_le_div_right (Nat.choose_le_choose 3 le))
  have split := card_filter_add_card_filter_not (s:=(cubeRule d).blocks) (fun B => B⊆zeroSites t)
  have all : (cubeRule d).blocks.card=blockNumber (2^d) := by
    rw [base_block_count (cubeRule d).isBlockDesign];simp [blockNumber,Cube]
  change ((cubeRule d).blocks.filter (·⊆zeroSites t)).card+(affectedBlocks t).card=_ at split
  change _≤blockNumber (2^d/2) at maxb
  omega

#print axioms contained_blocks
#print axioms zeroSites
#print axioms affectedBlocks
#print axioms affected_lower
end
end Erdos722.PathTransport
