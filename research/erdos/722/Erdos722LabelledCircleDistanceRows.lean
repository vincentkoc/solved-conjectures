import Erdos722ArithmeticAgreementRows
import Erdos722LabelledCircleInterpolation

/-! State the full agreement distribution on the actual labels and for
all incidence-preserving injections of the chosen Steiner systems. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint Matrix CircleInterpolation SublinePencils SublineEmbeddings
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W]

noncomputable def labelledLocus (v u : V ↪ W) := univ.filter (fun x ↦ v x=u x)

def realizesRow (D : Finset (Finset V)) (C : Finset (Finset W)) (row : ℕ → ℕ) : Prop :=
  (∃ u : V ↪ W,preserves D C u) ∧ ∀ u : V ↪ W,preserves D C u → ∀ j : ℕ,
    Nat.card {v : V ↪ W // preserves D C v ∧ (labelledLocus v u).card=j}=row j

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

omit [Fintype W] [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype L] in
theorem labelled_locus_map (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (v u : V ↪ W) :
    (labelledLocus v u).map l.toEmbedding=locus (Equiv.embeddingCongr l m v) (Equiv.embeddingCongr l m u) := by
  classical
  ext z
  obtain ⟨x,rfl⟩ := l.surjective z
  simp [labelledLocus,locus]

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem labelled_agreement_bin (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (u : V ↪ W) (j : ℕ) :
    Nat.card {v : V ↪ W // preserves (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype m) v ∧
      (labelledLocus v u).card=j}=
      ((fullMaps E F).filter (fun v ↦ (locus v (Equiv.embeddingCongr l m u)).card=j)).card := by
  classical
  let e := Equiv.embeddingCongr l m
  let T := (fullMaps E F).filter (fun v ↦ (locus v (e u)).card=j)
  have mem (v : V ↪ W) : (preserves (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype m) v ∧
      (labelledLocus v u).card=j) ↔ e v∈T := by
    change _ ↔ e v∈(fullMaps E F).filter _
    rw [mem_filter,preserves_labels E F l m v,←labelled_locus_map l m v u,card_map]
  rw [Nat.card_congr (e.subtypeEquiv mem),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem labelled_degree_table (ep : E≠⊤) (ec : 2<Fintype.card E) (ef : Nat.card E=Nat.card F)
    (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    {D n : ℕ} (sk : Fintype.card K=p^D) (sl : Fintype.card L=p^n) (pos : 0<D) (dv : D∣n) :
    realizesRow (Sublines.blocks E.subtype l) (Sublines.blocks F.subtype m) (agreementTable p D (p^n+1) D) := by
  classical
  have num := prime_degree_hom_count (K:=K) (L:=L) p p sk sl
  rw [if_pos ⟨rfl,dv⟩] at num
  have ne : Nonempty (K →+* L) := by
    by_contra! empty
    rw [Nat.card_of_isEmpty] at num
    omega
  obtain ⟨f⟩ := ne
  let e := Equiv.embeddingCongr l m
  let w := charted 1 1 f
  have full : w∈fullMaps E F := mem_filter.mpr ⟨mem_univ _,charted_full E F ef 1 1 f⟩
  refine ⟨⟨e.symm w,(preserves_labels E F l m _).mpr (by change e (e.symm w)∈_;simpa only [e.apply_symm_apply])⟩,?_⟩
  intro u hu j
  rw [labelled_agreement_bin E F l m]
  have count := full_agreement_table E F ep ec (e u) ((preserves_labels E F l m _).mp hu) p sk j
  simpa only [if_pos ef,num,show Fintype.card (OnePoint L)=Fintype.card L+1 from Fintype.card_option,sl] using count

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.labelledLocus
#print axioms Erdos722.CircleAgreementSets.realizesRow
#print axioms Erdos722.CircleAgreementSets.labelled_locus_map
#print axioms Erdos722.CircleAgreementSets.labelled_agreement_bin
#print axioms Erdos722.CircleAgreementSets.labelled_degree_table
