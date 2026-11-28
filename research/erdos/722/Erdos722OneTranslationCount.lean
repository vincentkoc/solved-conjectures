import Erdos722AffectedLatinBlocks
import Erdos722LatinProductRestrictions
import Erdos722LocalTranslationRestrictions

/-! # The fraction of all Latin fillings fixed by one translation -/
namespace Erdos722.PathTransport
open Finset Equiv QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def Preserves {d : ℕ} (M : Matching (Cube d)) (t : Cube d → Fibre) (a : AllFillings d) :=
  let D := (fullRule d M a).blocks
  (pointForm 1 1 t).finsetCongr.finsetCongr D=D

def blockLoss (d : ℕ) := blockNumber (2^d)-blockNumber (2^d/2)

/-- For any fixed nonzero translation the local restrictions cost a factor of at
least 3 on every affected block. If there is any fixed filling, its zero set
bounds the number of unaffected blocks by the hyperplane block count. -/
theorem one_translation {d : ℕ} (M : Matching (Cube d)) (t : Cube d → Fibre) (ne : t≠0) :
    3^(blockLoss d)*Nat.card {a // Preserves M t a} ≤ 55296^(blockNumber (2^d)) := by
  let Q := cubeRule d
  let A := (univ : Finset Q.blocks).filter fun B => B.val∈affectedBlocks t
  have ca : A.card=(affectedBlocks t).card := by
    rw [show A=Q.blocks.attach.filter (fun B => B.val∈affectedBlocks t) from rfl,
      filter_attach (fun B => B∈affectedBlocks t),card_map,card_attach]
    congr 1
    ext B
    simp only [mem_filter,affectedBlocks]
    tauto
  have active (B : Q.blocks) (h : B∈A) : localShift t B≠0 := by
    intro eq
    have off := (mem_filter.mp (mem_filter.mp h).2).2
    apply off
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    let j := (siteOrder d B).symm ⟨x,hx⟩
    have same : (siteOrder d B j).val=x := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨x,hx⟩)
    simpa only [localShift,same,Pi.zero_apply] using congrFun eq j
  have count := product_fixed_bound A (fun B => localShift t B) (Preserves M t) active
    (fun a ha B _ => local_fixed M a t ha B)
  have sites : Fintype.card Q.blocks=blockNumber (2^d) := by
    rw [Fintype.card_coe,base_block_count Q.isBlockDesign]; simp [Cube,blockNumber]
  rw [sites] at count
  by_cases h : Nonempty {a // Preserves M t a}
  · obtain ⟨⟨a,ha⟩⟩ := h
    have le := affected_lower (full_compatible d M a) t ne ha
    rw [← ca] at le
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)).trans count
  · have empty : IsEmpty {a // Preserves M t a} := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty,mul_zero]; exact Nat.zero_le _

#print axioms Preserves
#print axioms blockLoss
#print axioms one_translation
end
end Erdos722.PathTransport
