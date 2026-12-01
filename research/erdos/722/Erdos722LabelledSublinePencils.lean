import Erdos722TwoPencilRigidity

/-! Transport the two local incidence tests to the labelled point sets
used by the pinned Steiner predicate. -/
namespace Erdos722.SublinePencils
open Matrix OnePoint Finset HoleGeometry
variable {K V : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype V]

def labelledPencil (E : Subfield K) [Fintype E] (l : V ≃ OnePoint K) (u : Equiv.Perm V) (t : V) : Prop :=
  ∀ B∈Sublines.blocks E.subtype l,t∈B → B.map u.toEmbedding∈Sublines.blocks E.subtype l

def inChart (l : V ≃ OnePoint K) (u : Equiv.Perm V) : Equiv.Perm (OnePoint K) :=
  (l.symm.trans u).trans l

theorem labelled_block_iff (E : Subfield K) [Fintype E] (l : V ≃ OnePoint K) (B : Finset V) :
    B∈Sublines.blocks E.subtype l ↔ B.map l.toEmbedding∈design E := by
  classical
  have natural (g : GL (Fin 2) K) : (Sublines.subline E.subtype l g).map l.toEmbedding=
      Sublines.subline E.subtype (Equiv.refl _) g := by
    simp [Sublines.subline,map_eq_image,image_image,Function.comp_def]
  simp only [design,Sublines.blocks,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,natural g⟩
  · rintro ⟨g,h⟩
    exact ⟨g,Finset.map_injective _ (h.trans (natural g).symm)⟩

theorem labelled_pencil_iff (E : Subfield K) [Fintype E] (l : V ≃ OnePoint K)
    (u : Equiv.Perm V) (t : V) : labelledPencil E l u t ↔ sendsPencil E (inChart l u) (l t) := by
  have square (B : Finset V) : (B.map u.toEmbedding).map l.toEmbedding=
      (B.map l.toEmbedding).map (inChart l u).toEmbedding := by
    rw [Finset.map_map,Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun x ↦ by simp [inChart]
  constructor
  · intro h B hb ht
    let A := B.map l.symm.toEmbedding
    have eq : A.map l.toEmbedding=B := by
      ext p
      obtain ⟨x,rfl⟩ := l.surjective p
      refine (mem_map' _).trans ?_
      simpa only [l.symm_apply_apply] using (show l.symm (l x)∈A ↔ l x∈B from mem_map' _)
    have ha := (labelled_block_iff E l A).mpr (eq.symm ▸ hb)
    have at' : t∈A := (mem_map' l.toEmbedding).mp (show l t∈A.map l.toEmbedding from eq.symm ▸ ht)
    have mapped := (labelled_block_iff E l _).mp (h A ha at')
    rwa [square,eq] at mapped
  · intro h A ha ht
    apply (labelled_block_iff E l _).mpr
    rw [square]
    exact h _ ((labelled_block_iff E l A).mp ha) ((mem_map' _).mpr ht)

theorem labelled_two_pencils (E F : Subfield K) [Fintype E] [Fintype F] (ep : E≠⊤) (fp : F≠⊤)
    (ec : 2<Fintype.card E) (fc : 2<Fintype.card F) (l : V ≃ OnePoint K) (u : Equiv.Perm V)
    {t s : V} (ts : t≠s) :
    (Sublines.blocks E.subtype l).IsBlockDesign 3 (Fintype.card E+1) ∧
    (Sublines.blocks F.subtype l).IsBlockDesign 3 (Fintype.card F+1) ∧
    (labelledPencil E l u t ∧ labelledPencil F l u s ↔
      ∃ (g : GL (Fin 2) K) (e : K ≃+* K),∀ x,l (u x)=g • fieldLift e (l x)) := by
  refine ⟨Sublines.blocks_isBlockDesign _ _,Sublines.blocks_isBlockDesign _ _,?_⟩
  rw [labelled_pencil_iff,labelled_pencil_iff,two_pencils_iff E F ep fp ec fc (l.injective.ne ts)]
  constructor
  · rintro ⟨g,e,h⟩
    exact ⟨g,e,fun x ↦ by simpa [inChart] using h (l x)⟩
  · rintro ⟨g,e,h⟩
    exact ⟨g,e,fun y ↦ by simpa [inChart] using h (l.symm y)⟩

#print axioms labelledPencil
#print axioms inChart
#print axioms labelled_block_iff
#print axioms labelled_pencil_iff
#print axioms labelled_two_pencils
end Erdos722.SublinePencils
