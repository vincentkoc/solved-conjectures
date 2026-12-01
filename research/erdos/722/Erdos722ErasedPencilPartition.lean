import Erdos722TwoErasedPencilDirections

/-! After deleting the pole, the omitted blocks partition the entire
affine chart into translates of one scalar direction. -/
namespace Erdos722.ErasedDirections
open Finset OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

noncomputable def omitted (d : K) := (design E).filter fun B ↦ ∞∈B ∧ ¬visible E d B

theorem omitted_translate (d : K) (d0 : d≠0) (x : K) :
    ∃ B∈omitted E d,∀ y : K,(↑y : OnePoint K)∈B ↔ y∈axis E x d := by
  obtain ⟨B,hB,hi,mem⟩ := affine_block E (show x≠x+d by simpa using d0)
  have chart (y : K) : (↑y : OnePoint K)∈B ↔ y∈axis E x d := by simpa only [line,add_sub_cancel_left] using mem y
  refine ⟨B,mem_filter.mpr ⟨hB,hi,?_⟩,chart⟩
  rintro ⟨a,b,ha,hb,dir⟩
  obtain ⟨u,hu⟩ := (chart a).mp ha
  obtain ⟨v,hv⟩ := (chart b).mp hb
  exact dir ⟨v-u,by rw [hu,hv];push_cast;ring⟩

theorem omitted_partition (d : K) (d0 : d≠0) (x : K) :
    ∃! B : Finset (OnePoint K),B∈omitted E d ∧ (↑x : OnePoint K)∈B := by
  obtain ⟨B,hB,mem⟩ := omitted_translate E d d0 x
  have bx := (mem x).mpr (show x∈axis E x d from ⟨0,by simp⟩)
  refine ⟨B,⟨hB,bx⟩,?_⟩
  rintro C ⟨hC,cx⟩
  obtain ⟨cm,ci,invis⟩ := mem_filter.mp hC
  obtain ⟨bm,bi,_⟩ := mem_filter.mp hB
  obtain ⟨a,b,ab,ca,cb⟩ := block_two_finite E C cm ci
  obtain ⟨y,xy,cy⟩ : ∃ y : K,x≠y ∧ (↑y : OnePoint K)∈C := by
    by_cases eq : x=a
    · exact ⟨b,eq ▸ ab,cb⟩
    · exact ⟨a,eq,ca⟩
  have hv : y-x∈axis E 0 d := by
    by_contra outside
    exact invis ⟨x,y,cx,cy,outside⟩
  obtain ⟨k,hk⟩ := hv
  have by' := (mem y).mpr (show y∈axis E x d from ⟨k,by linear_combination hk⟩)
  exact pencil_unique E xy cm bm ci cx cy bi bx by'

#print axioms omitted
#print axioms omitted_translate
#print axioms omitted_partition
end Erdos722.ErasedDirections
