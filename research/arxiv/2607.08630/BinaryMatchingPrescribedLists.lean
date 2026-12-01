import BinaryMatchingDeletedHistogram

/-! For a prescribed ordered list the stable count counts precisely the distinct underlying matchings. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset

theorem horizontal_counts {X Y W V D : Type*} [Fintype X] [Fintype Y] [DecidableEq W]
    [DecidableEq V] [Zero D] (e : W ≃ V × D) (f : X → W) (v : Y → W)
    (hf : ∀ x, (e (f x)).2=0) (hv : ∀ i, (e (v i)).2=0) :
    (∀ d, Fintype.card {x // f x=d} = 2*Fintype.card {i // v i=d}) ↔
    ∀ b, Fintype.card {x // (e (f x)).1=b} = 2*Fintype.card {i // (e (v i)).1=b} := by
  classical
  have px (b : V) : Fintype.card {x // f x=e.symm (b,0)} = Fintype.card {x // (e (f x)).1=b} := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro x
    rw [← e.apply_eq_iff_eq,e.apply_symm_apply,Prod.ext_iff,hf]
    simp
  have py (b : V) : Fintype.card {i // v i=e.symm (b,0)} = Fintype.card {i // (e (v i)).1=b} := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro i
    rw [← e.apply_eq_iff_eq,e.apply_symm_apply,Prod.ext_iff,hv]
    simp
  constructor
  · intro c b
    exact (px b).symm.trans ((c _).trans (congrArg (2*·) (py b)))
  · intro c d
    by_cases hz : (e d).2=0
    · have eq : d=e.symm ((e d).1,0) := e.injective (by simp [Prod.ext_iff,hz])
      rw [eq,px,py]
      exact c _
    · have ex : IsEmpty {x // f x=d} := ⟨fun x => hz (x.property ▸ hf x.val)⟩
      have ey : IsEmpty {i // v i=d} := ⟨fun i => hz (i.property ▸ hv i.val)⟩
      simp

open Classical in
theorem list_matching_iff {h t : ℕ} (hs : 2 ≤ h+t) (a : 𝔽₂ h)
    (v : Fin (2^(h+t-1)) → 𝔽₂ (h+t)) (hv : ∀ i, (splitCube h t (v i)).2=0)
    (f : Pairing (𝔽₂ (h+t))) :
    Witness v f ↔ f ∈ cubeRealizations h t a (2 • reducedHistogram a (fun i => (splitCube h t (v i)).1)) := by
  let e := splitCube h t
  let F := fun x => x+f.mate x
  have sizes : Fintype.card (𝔽₂ (h+t)) = 2*Fintype.card (Fin (2^(h+t-1))) := by
    rw [cube_card,Fintype.card_fin]
    conv_lhs => rw [show h+t=(h+t-1)+1 by omega,pow_succ']
  change Witness v f ↔ _ ∈ univ.filter _
  rw [mem_filter]
  simp only [mem_univ,true_and]
  change Witness v f ↔ (∀ x,(e (F x)).2=0) ∧ reducedHistogram a (fun x => (e (F x)).1) =
    2 • reducedHistogram a (fun i => (e (v i)).1)
  rw [histogram_iff _ _ _ sizes]
  constructor
  · intro w
    have vert : ∀ x,(e (F x)).2=0 := by
      obtain ⟨p,hp,dat⟩ := w
      intro x
      obtain ⟨⟨i,j⟩,rfl⟩ := p.surjective x
      have he := endpoints p i
      rw [hp] at he
      fin_cases j
      · change (e (p (i,0)+f.mate (p (i,0)))).2=0
        rw [he.1,dat]
        exact hv i
      · change (e (p (i,1)+f.mate (p (i,1)))).2=0
        rw [he.2,add_comm (p (i,1)) (p (i,0)),dat i]
        exact hv i
    exact ⟨vert,(horizontal_counts e.toEquiv F v vert hv).mp ((original_label_iff v f).mp w)⟩
  · rintro ⟨vert,counts⟩
    exact (original_label_iff v f).mpr ((horizontal_counts e.toEquiv F v vert hv).mpr counts)

#print axioms Arxiv.«2607.08630».ProfileCounts.horizontal_counts
#print axioms Arxiv.«2607.08630».ProfileCounts.list_matching_iff

end Arxiv.«2607.08630».ProfileCounts
