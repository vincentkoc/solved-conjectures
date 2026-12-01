import Erdos722PencilSupportTransport

/-! The same normalization sends every scalar block family through a
projectivity and then back to the prescribed labels. -/
namespace Erdos722.CompositumPencils
open Matrix OnePoint Finset SublinePencils
open scoped Classical
variable {K V : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype V]

def chartEquiv (l : V ≃ OnePoint K) (g : GL (Fin 2) K) : OnePoint K ≃ V :=
  (MulAction.toPerm g).trans l.symm

omit [Fintype K] [Fintype V] in
theorem chart_subline (S : Subfield K) [Fintype S] (l : V ≃ OnePoint K) (g h : GL (Fin 2) K) :
    (Sublines.subline S.subtype (Equiv.refl _) h).map (chartEquiv l g).toEmbedding=
      Sublines.subline S.subtype l (g*h) := by
  simp [Sublines.subline,map_eq_image,image_image,Function.comp_def,chartEquiv,mul_smul]

theorem chart_blocks (S : Subfield K) [Fintype S] (l : V ≃ OnePoint K) (g : GL (Fin 2) K)
    (B : Finset (OnePoint K)) :
    B∈design S ↔ B.map (chartEquiv l g).toEmbedding∈Sublines.blocks S.subtype l := by
  simp only [design,Sublines.blocks,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨g*h,chart_subline S l g h⟩
  · rintro ⟨h,eq⟩
    refine ⟨g⁻¹*h,Finset.map_injective (chartEquiv l g).toEmbedding ?_⟩
    simpa [chart_subline] using eq

theorem standard_support (E F : Subfield K) [Fintype E] [Fintype F] [Fintype (E⊔F : Subfield K)] :
    support (design E∪design F) ∞ (finiteFrame (0:K) 1)=Sublines.subline (E⊔F).subtype (Equiv.refl _) 1 := by
  let J := E⊔F
  obtain ⟨B,hB,hi,hz,ho,eq⟩ := support_at_pole E F 0 1 one_ne_zero
  rw [eq]
  have hm (a : OnePoint J) : a.map J.subtype∈Sublines.subline J.subtype (Equiv.refl _) 1 := by
    change a.map J.subtype∈univ.image _
    exact mem_image.mpr ⟨a,mem_univ _,by simp⟩
  have inBlocks : Sublines.subline J.subtype (Equiv.refl _) 1∈design J := by
    simp only [design,Sublines.blocks,mem_filter,mem_univ,true_and]
    exact ⟨1,rfl⟩
  exact pencil_unique J (show (0:K)≠0+1 by simp) hB inBlocks hi hz ho
    (by simpa using hm ∞) (by simpa using hm (↑(0:J))) (by simpa using hm (↑(1:J)))

theorem transported_support (E F : Subfield K) [Fintype E] [Fintype F] [Fintype (E⊔F : Subfield K)]
    (l : V ≃ OnePoint K) (g : GL (Fin 2) K) :
    support (Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l) (chartEquiv l g ∞)
      (pairMap (chartEquiv l g) (finiteFrame (0:K) 1))=Sublines.subline (E⊔F).subtype l g := by
  have nat (B : Finset (OnePoint K)) : B∈design E∪design F ↔
      B.map (chartEquiv l g).toEmbedding∈Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l := by
    rw [mem_union,mem_union,chart_blocks E l g,chart_blocks F l g]
  rw [←support_map _ _ _ nat,standard_support,chart_subline,mul_one]

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.chartEquiv
#print axioms Erdos722.CompositumPencils.chart_subline
#print axioms Erdos722.CompositumPencils.chart_blocks
#print axioms Erdos722.CompositumPencils.standard_support
#print axioms Erdos722.CompositumPencils.transported_support
