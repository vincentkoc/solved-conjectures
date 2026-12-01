import PittelUniformRankPrefixes

/-! An exact partition of row profiles by their occupied worker set. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

theorem mem_include {n : ℕ} {V W : Type*} (e : V ↪ W) (r : Rows n V) (w : W) :
    w ∈ support (includeRows e r) ↔ ∃ x ∈ support r, e x=w := by
  constructor
  · intro hw
    obtain ⟨i,j,h⟩ := (mem_support _ _).1 hw
    exact ⟨r i j,(mem_support _ _).2 ⟨i,j,rfl⟩,h⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,j,rfl⟩ := (mem_support _ _).1 hx
    exact (mem_support _ _).2 ⟨i,j,rfl⟩

noncomputable def onSupport {n : ℕ} {W : Type*} (s : Finset W)
    (r : {r : Rows n W // support r=s}) : Rows n s :=
  fun i => ⟨fun j => ⟨r.val i j,(Finset.ext_iff.mp r.property _).mp ((mem_support r.val _).2 ⟨i,j,rfl⟩)⟩,
    fun _ _ h => (r.val i).injective (congrArg Subtype.val h)⟩

theorem onSupport_covers {n : ℕ} {W : Type*} (s : Finset W)
    (r : {r : Rows n W // support r=s}) : Covers (onSupport s r) := by
  rintro ⟨w,hw⟩
  obtain ⟨i,j,h⟩ := (mem_support r.val w).1 (r.property.symm ▸ hw)
  exact ⟨i,j,Subtype.ext h⟩

theorem include_support_eq {n : ℕ} {W : Type*} (s : Finset W)
    (r : Rows n s) (h : Covers r) :
    support (includeRows (Function.Embedding.subtype (· ∈ s)) r)=s := by
  ext w
  rw [mem_include]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact v.property
  · intro hw
    exact ⟨⟨w,hw⟩,(mem_support _ _).2 (h _),rfl⟩

noncomputable def supportFibre {n : ℕ} {W : Type*} (s : Finset W) :
    {r : Rows n W // support r=s} ≃ {r : Rows n s // Covers r} where
  toFun r := ⟨onSupport s r,onSupport_covers s r⟩
  invFun r := ⟨includeRows (Function.Embedding.subtype (· ∈ s)) r.val,
    include_support_eq s r.val r.property⟩
  left_inv r := by apply Subtype.ext; funext i; exact Function.Embedding.ext (fun _ => rfl)
  right_inv r := by apply Subtype.ext; funext i; exact Function.Embedding.ext (fun _ => rfl)

noncomputable def coversEquiv {n : ℕ} {V W : Type*} (e : V ≃ W) :
    {r : Rows n V // Covers r} ≃ {r : Rows n W // Covers r} where
  toFun r := ⟨includeRows e.toEmbedding r.val, fun w => by
    obtain ⟨i,j,h⟩ := r.property (e.symm w)
    exact ⟨i,j,e.eq_symm_apply.mp h⟩⟩
  invFun r := ⟨includeRows e.symm.toEmbedding r.val, fun v => by
    obtain ⟨i,j,h⟩ := r.property (e v)
    exact ⟨i,j,e.symm_apply_eq.mpr h⟩⟩
  left_inv r := by apply Subtype.ext; funext i; exact Function.Embedding.ext (fun _ => e.symm_apply_apply _)
  right_inv r := by apply Subtype.ext; funext i; exact Function.Embedding.ext (fun _ => e.apply_symm_apply _)

#print axioms Arxiv.«1701.08900».RankPatterns.supportFibre
#print axioms Arxiv.«1701.08900».RankPatterns.coversEquiv

end Arxiv.«1701.08900».RankPatterns
