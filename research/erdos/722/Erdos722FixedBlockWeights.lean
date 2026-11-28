import Erdos722LocalTranslationCensus
import Erdos722ExactFixedProduct

/-! # A fixed translation contributes one explicit factor per base block -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings FourSymbolTranslations
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem symbol_count (v : Packed) :
    weight (pattern v)=((univ : Finset S).filter (fun j => decodeDirection v j≠0)).card := by
  exact (by decide +kernel : ∀ v : Packed,
    weight (pattern v)=((univ : Finset S).filter (fun j => decodeDirection v j≠0)).card) v

theorem local_support_size (t : Assignment) :
    weight (pattern (pack (fun j => symbolDirection (t j))))=(univ.filter (fun j => t j≠0)).card := by
  rw [symbol_count]
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  change pack.symm (pack _) j≠0 ↔ _
  rw [Equiv.symm_apply_apply]
  exact not_congr ((symbolDirection.injective.eq_iff' symbol_direction_zero) : symbolDirection (t j)=0 ↔ t j=0)

theorem local_support_block {d : ℕ} (t : Cube d → Fibre) (B : (cubeRule d).blocks) :
    (univ.filter (fun j => localShift t B j≠0)).card=(B.val\zeroSites t).card := by
  let e := siteOrder d B
  let f : S ↪ Cube d := e.toEmbedding.trans (Function.Embedding.subtype _)
  have same : (univ.filter (fun j => localShift t B j≠0)).map f=B.val\zeroSites t := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨(e j).prop,fun h => (mem_filter.mp hj).2 (mem_filter.mp h).2⟩
    · intro hx
      obtain ⟨hb,hz⟩ := mem_sdiff.mp hx
      let j := e.symm ⟨x,hb⟩
      have val : f j=x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hb⟩)
      apply mem_map.mpr
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,val⟩
      change t (f j)≠0
      rw [val]
      exact fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [←same,card_map]

def flatProduct {d : ℕ} (C : Finset (Cube d)) :=
  ∏ B : (cubeRule d).blocks, fixedAtWeight (B.val\C).card

theorem fixed_count_zero_set {d : ℕ} (M : Matching (Cube d)) (t : Cube d → Fibre) :
    fixedCount M t=flatProduct (zeroSites t) := by
  rw [fixed_count_product]
  apply prod_congr rfl
  intro B _
  rw [fixed_fibre_cubes,local_support_size,local_support_block]

#print axioms local_support_size
#print axioms local_support_block
#print axioms flatProduct
#print axioms fixed_count_zero_set
end
end Erdos722.PathTransport
