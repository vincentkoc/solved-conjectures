import HosoyaQuarticRadicals
import HosoyaQuarticModularWitnesses

/-! From Frobenius fixed counts to action on the quartic radical coordinates. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial Erdos478 Erdos478.FrobeniusCounts MulAction
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

private theorem root_mem (i : Test) (x : K) :
    x ∈ ((form ℤ i).map (Int.castRingHom ℚ)).rootSet K ↔ (form K i).IsRoot x := by
  rw [form_map,(form_monic ℚ i).mem_rootSet,IsRoot.def,←eval_map_algebraMap,form_map]

theorem fixed_pos_iff (i : Test) (g : Aut K) :
    0 < fixed K (form ℤ i) g ↔ ∃ x : K, (form K i).IsRoot x ∧ g x=x := by
  change 0 < Nat.card (fixedBy (rootType K (form ℤ i)) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨⟨x,hx⟩,hg⟩⟩,_⟩
    exact ⟨x,(root_mem i x).mp hx,congrArg Subtype.val (mem_fixedBy.mp hg)⟩
  · rintro ⟨x,hx,hg⟩
    exact ⟨⟨⟨⟨x,(root_mem i x).mpr hx⟩,mem_fixedBy.mpr (Subtype.ext hg)⟩⟩,inferInstance⟩

theorem all_fixed (i : Test) (h : Aut K) (full : fixed K (form ℤ i) h=size i) :
    ∀ x : K, (form K i).IsRoot x → h x=x := by
  classical
  let Y := rootType K (form ℤ i)
  let S := fixedBy Y h
  have card : Nat.card S=Nat.card Y := by
    apply le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    calc
      Nat.card Y ≤ ((form ℤ i).map (Int.castRingHom ℚ)).natDegree :=
        ((form ℤ i).map (Int.castRingHom ℚ)).ncard_rootSet_le K
      _ ≤ (form ℤ i).natDegree := natDegree_map_le
      _ = size i := form_degree _ _
      _ = Nat.card S := full.symm
  let _ : Fintype S := Fintype.ofFinite _
  have eq : S=Set.univ := (set_fintype_card_eq_univ_iff S).mp (by simpa using card)
  intro x hx
  let y : Y := ⟨x,(root_mem i x).mpr hx⟩
  have hy : y ∈ S := eq ▸ Set.mem_univ y
  exact congrArg Subtype.val (mem_fixedBy.mp hy)

theorem fixed_left (i : Test) (h g : Aut K) (full : fixed K (form ℤ i) h=size i) :
    fixed K (form ℤ i) (h*g)=fixed K (form ℤ i) g := by
  let Y := rootType K (form ℤ i)
  have act (z : Y) : h • z=z := Subtype.ext (all_fixed i h full z.val ((root_mem i z.val).mp z.prop))
  have equal : fixedBy Y (h*g)=fixedBy Y g := by ext y; simp only [mem_fixedBy,mul_smul,act]
  change Nat.card (fixedBy Y (h*g))=Nat.card (fixedBy Y g)
  rw [equal]

theorem fixed_none (i : Test) (g : Aut K) (zero : fixed K (form ℤ i) g=0) :
    ∀ x : K, (form K i).IsRoot x → g x≠x := by
  intro x hx hx'
  have pos := (fixed_pos_iff i g).mpr ⟨x,hx,hx'⟩
  omega

#print axioms fixed_left
#print axioms all_fixed
end
end Arxiv.«2211.10788».QuarticTests
