import Green53ShortestQuotientWords
import Green50Diameter

/-! # The number of labels in each shortest-word section -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2

noncomputable def unit_alphabet (s : ℕ) : Finset (Cube s) := insert 0 (univ.image unit_word)

theorem unit_card (s : ℕ) : (unit_alphabet s).card=s+1 := by
  classical
  have val (j : Fin s) : unit_word j j=1 := by simp [unit_word]
  have nz : (0:Cube s)∉univ.image unit_word := by
    rintro h
    obtain ⟨j,_,eqn⟩ := mem_image.mp h
    have v := congrFun eqn j
    simpa [val] using v
  have inj : Function.Injective (unit_word (n:=s)) := by
    intro i j eqn
    by_contra ne
    have h := congrFun eqn i
    simpa [unit_word,Pi.single_apply,ne,Ne.symm ne] using h
  simp [unit_alphabet,nz,card_image_of_injective _ inj]

theorem section_cap {d s : ℕ} {A : Finset (Cube d)} {v : Fin s→Cube d} (hs : 3≤ s)
    (zero : 0∈A) (short : shortest_word A v) (a : Cube d) :
    (univ.filter fun x : Cube s => combine v x+a∈A).card≤ s+1 := by
  classical
  let U := univ.filter fun x : Cube s => combine v x+a∈A
  let B := ((unit_alphabet s)×ˢ({0}:Finset F)) ∪ (U×ˢ({1}:Finset F))
  let L := (combine v).coprod ((LinearMap.id : F→ₗ[F] F).smulRight a)
  have app (x : Cube s) (b : F) : L (x,b)=combine v x+b • a := rfl
  have image : B.image L⊆A := by
    intro w hw
    obtain ⟨⟨x,b⟩,inB,rfl⟩ := mem_image.mp hw
    rw [app]
    rcases mem_union.mp inB with z|o
    · obtain ⟨inside,hb⟩ := mem_product.mp z
      have zz : b=0 := mem_singleton.mp hb
      rw [zz,zero_smul,add_zero]
      rcases mem_insert.mp inside with h|h
      · change x=0 at h
        rw [h,map_zero]; exact zero
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        simpa only [combine_column] using short.1 i
    · obtain ⟨inside,hb⟩ := mem_product.mp o
      have oo : b=1 := mem_singleton.mp hb
      simpa [oo] using (mem_filter.mp inside).2
  let cols (j : Fin s) := (unit_word j,(0:F))
  have elem (j : Fin s) : cols j∈B :=
    mem_union_left _ (mem_product.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩),mem_singleton_self _⟩)
  have minimal (m : ℕ) (lt : m< s) : ∑ j,cols j∉m • B := by
    intro hm
    have e := mem_image_of_mem L hm
    rw [image_nsmul,map_sum] at e
    have eqn (j : Fin s) : L (cols j)=v j := by simp [cols,app,combine_column]
    simp only [eqn] at e
    exact short.2 _ lt (nsmul_subset_nsmul_left image e)
  have bound := Green50Diameter.diameter_density cols B hs elem minimal
  have disj : Disjoint ((unit_alphabet s)×ˢ({0}:Finset F)) (U×ˢ({1}:Finset F)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have a := mem_singleton.mp (mem_product.mp hz).2
    have b := mem_singleton.mp (mem_product.mp hz').2
    exact zero_ne_one (a.symm.trans b)
  have card : B.card=s+1+U.card := by
    dsimp only [B]; rw [card_union_of_disjoint disj,card_product,card_product,unit_card]
    simp only [card_singleton,mul_one]
  rw [card] at bound
  simp only [Fintype.card_prod,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card] at bound
  change U.card≤ s+1
  have factor : (s+1)*(2^s*2)=2^s*((s+1)+(s+1)) := by ring
  rw [factor] at bound
  have cut := Nat.le_of_mul_le_mul_left bound (by positivity : 0<2^s)
  omega

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.unit_alphabet
#print axioms Green53SectionMaskCodimension.unit_card
#print axioms Green53SectionMaskCodimension.section_cap
