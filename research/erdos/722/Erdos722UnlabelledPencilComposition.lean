import Erdos722ProjectiveCompositionCharts

/-! Compose on the common labelled point set by collecting the distinct
supports of all valid pole-and-pair components of the union. -/
namespace Erdos722.CompositumPencils
open Finset OnePoint Matrix SublinePencils
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def compose (D C : Finset (Finset V)) : Finset (Finset V) :=
  univ.filter (fun B ↦ ∃ (t : V) (f : V×V),properFrame t f ∧ B=support (D∪C) t f)

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
  [Fintype E] [Fintype F] [Fintype (E⊔F : Subfield K)]

theorem every_component_block (l : V ≃ OnePoint K) (t : V) (f : V×V) (proper : properFrame t f) :
    ∃ g : GL (Fin 2) K,support (Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l) t f=
      Sublines.subline (E⊔F).subtype l g := by
  obtain ⟨g,hi,hx,hy⟩ := Sublines.exists_frame (l.injective.ne proper.1.symm)
    (l.injective.ne proper.2.1.symm) (l.injective.ne proper.2.2)
  refine ⟨g,?_⟩
  have ht : chartEquiv l g ∞=t := l.symm_apply_eq.mpr hi
  have hf : pairMap (chartEquiv l g) (finiteFrame (0:K) 1)=f := by
    apply Prod.ext
    · exact l.symm_apply_eq.mpr hx
    · simpa only [pairMap,finiteFrame,chartEquiv,Equiv.trans_apply,MulAction.toPerm_apply,zero_add] using
        (l.symm_apply_eq.mpr hy)
  simpa only [ht,hf] using transported_support E F l g

theorem compose_eq (l : V ≃ OnePoint K) :
    compose (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype l)=Sublines.blocks (E⊔F).subtype l := by
  ext B
  simp only [compose,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨t,f,h,rfl⟩
    simpa only [Sublines.blocks,mem_filter,mem_univ,true_and] using every_component_block E F l t f h
  · intro hb
    obtain ⟨g,rfl⟩ : ∃ g,B=Sublines.subline (E⊔F).subtype l g := by simpa only [Sublines.blocks,mem_filter,mem_univ,true_and] using hb
    let e := chartEquiv l g
    have h := (proper_finite (0:K) 1).mpr one_ne_zero
    exact ⟨e ∞,pairMap e (finiteFrame (0:K) 1),⟨e.injective.ne h.1,e.injective.ne h.2.1,e.injective.ne h.2.2⟩,
      (transported_support E F l g).symm⟩

theorem compose_isBlockDesign (l : V ≃ OnePoint K) :
    (compose (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype l)).IsBlockDesign 3
      (Fintype.card (E⊔F : Subfield K)+1) := by
  rw [compose_eq]
  exact Sublines.blocks_isBlockDesign _ _

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.compose
#print axioms Erdos722.CompositumPencils.every_component_block
#print axioms Erdos722.CompositumPencils.compose_eq
#print axioms Erdos722.CompositumPencils.compose_isBlockDesign
