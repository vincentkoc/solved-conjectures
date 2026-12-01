import Erdos722PrimitiveCircleLandmarks
import Erdos722LabelledSublinePencils

/-! Transport triple multiplicities and separating fourth landmarks to
arbitrary point labels, with the actual block-image predicate on both sets. -/
namespace Erdos722.CircleInterpolation
open Matrix OnePoint Finset SublinePencils SublineEmbeddings
open scoped Classical
variable {V W : Type*}

def preserves (D : Finset (Finset V)) (C : Finset (Finset W)) (u : V ↪ W) : Prop := ∀ B∈D,B.map u∈C

def landmarkProfile (D : Finset (Finset V)) (C : Finset (Finset W)) (multiplicity : ℕ) : Prop :=
  ∀ h : Fin 3 ↪ V,(∀ j : Fin 3 ↪ W,
    Nat.card {u : V ↪ W // preserves D C u ∧ ∀ i,u (h i)=j i}=multiplicity) ∧
    ∃ x : V,(∀ i,x≠h i) ∧ ∀ u v : V ↪ W,preserves D C u → preserves D C v →
      (∀ i,u (h i)=v (h i)) → u x=v x → u=v

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [Fintype V] [Fintype W] (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem preserves_labels (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (u : V ↪ W) :
    preserves (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype m) u ↔
      Equiv.embeddingCongr l m u∈fullMaps E F := by
  classical
  let e := Equiv.embeddingCongr l m
  have square (B : Finset V) : (B.map u).map m.toEmbedding=(B.map l.toEmbedding).map (e u) := by
    rw [Finset.map_map,Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun x ↦ by simp [e]
  simp only [fullMaps,mem_filter,mem_univ,true_and]
  constructor
  · intro property B hb
    let A := l.finsetCongr.symm B
    have cancel : A.map l.toEmbedding=B := l.finsetCongr.apply_symm_apply B
    have mapped := (labelled_block_iff F m _).mp (property A ((labelled_block_iff E l A).mpr (cancel ▸ hb)))
    rwa [square,cancel] at mapped
  · intro property B hb
    apply (labelled_block_iff F m _).mpr
    rw [square]
    exact property _ ((labelled_block_iff E l _).mp hb)

theorem labelled_profile (ep : E≠⊤) (ec : 2<Fintype.card E) (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) :
    landmarkProfile (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype m)
      (if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) := by
  classical
  let e := Equiv.embeddingCongr l m
  have atPoint (u : V ↪ W) (x : V) : e u (l x)=m (u x) := by simp [e]
  intro h
  let h' := h.trans l.toEmbedding
  constructor
  · intro j
    let j' := j.trans m.toEmbedding
    let T := (fullMaps E F).filter (fun u ↦ ∀ i,u (h' i)=j' i)
    have mem (u : V ↪ W) : (preserves (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype m) u ∧ ∀ i,u (h i)=j i) ↔ e u∈T := by
      change _ ↔ e u∈(fullMaps E F).filter _
      rw [mem_filter]
      change _ ↔ Equiv.embeddingCongr l m u∈fullMaps E F ∧ _
      rw [←preserves_labels E F l m u]
      apply and_congr_right
      intro _
      exact forall_congr' fun i ↦ by change u (h i)=j i ↔ e u (l (h i))=m (j i);rw [atPoint,m.injective.eq_iff]
    rw [Nat.card_congr (e.subtypeEquiv mem),Nat.card_eq_fintype_card,Fintype.card_coe]
    exact ordered_triple_count E F ep ec h' j'
  · obtain ⟨x,hx,det⟩ := separating_four E F ep ec h'
    refine ⟨l.symm x,fun i eq ↦ hx (mem_map.mpr ⟨i,mem_univ _,?_⟩),?_⟩
    · exact (congrArg l eq).symm.trans (l.apply_symm_apply x)
    intro u v hu hv agree last
    apply e.injective
    apply det _ ((preserves_labels E F l m u).mp hu) _ ((preserves_labels E F l m v).mp hv)
    · intro i
      exact (atPoint u (h i)).trans ((congrArg m (agree i)).trans (atPoint v (h i)).symm)
    · simpa only [l.apply_symm_apply] using (atPoint u (l.symm x)).trans ((congrArg m last).trans (atPoint v (l.symm x)).symm)

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.preserves
#print axioms Erdos722.CircleInterpolation.landmarkProfile
#print axioms Erdos722.CircleInterpolation.preserves_labels
#print axioms Erdos722.CircleInterpolation.labelled_profile
