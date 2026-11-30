import Green51VacantPlaneFamily
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Affine enclosure and the rank of the anchored binary matrix -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51OmissionHyperplaneWindow Module
open scoped Classical

noncomputable def cloud {d a : ℕ} (x : Cube d) (u : Fin a → Cube d) :=
  insert x (univ.image (fun i => x + u i))

theorem enclosed_cloud_iff {d a : ℕ} (x : Cube d) (u : Fin a → Cube d) :
    enclosed (cloud x u) ↔ Submodule.span Bit (Set.range u) ≠ ⊤ := by
  rw [enclosed_iff]
  constructor
  · rintro ⟨f,c,ne,all⟩ top
    have hx := all x (mem_insert_self ..)
    have ker : Submodule.span Bit (Set.range u) ≤ f.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      have hi := all (x+u i) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
      rw [map_add,hx] at hi
      exact (add_eq_left.mp hi : f (u i)=0)
    rw [top,top_le_iff] at ker
    exact ne (LinearMap.ker_eq_top.mp ker)
  · intro h
    obtain ⟨f,ne,ker⟩ := (Submodule.span Bit (Set.range u)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    refine ⟨f,f x,ne,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hi
    · rfl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    have zero : f (u i)=0 := ker (Submodule.subset_span ⟨i,rfl⟩)
    rw [map_add,zero,add_zero]

theorem columns_iff {d a : ℕ} (u : Matrix (Fin a) (Fin d) Bit) :
    LinearIndependent Bit u.col ↔ Submodule.span Bit (Set.range u.row) = ⊤ := by
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank,
    ← Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_row]
  have dim : finrank Bit (Cube d)=d := finrank_fin_fun ..
  constructor
  · intro eq
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,dim]
    exact eq.le
  · intro eq
    rw [eq,finrank_top,dim]

theorem cloud_full_rank {d a : ℕ} (x : Cube d) (u : Matrix (Fin a) (Fin d) Bit) :
    ¬enclosed (cloud x u.row) ↔ LinearIndependent Bit u.col := by
  rw [enclosed_cloud_iff,not_ne_iff,columns_iff]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.enclosed_cloud_iff
#print axioms Green51ConditionalPlaneRanks.columns_iff
#print axioms Green51ConditionalPlaneRanks.cloud_full_rank
