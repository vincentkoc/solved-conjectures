import Green51MissingPlaneRecognition

/-! # The hyperplane event in the pinned largest-coset dimension -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles Module
open scoped Classical Pointwise

theorem direction_kernel {n : ℕ} (W : Submodule Bit (Cube (n+2)))
    (rank : n+2≤finrank Bit W+1) : ∃ f : Form (n+2), f≠0 ∧ f.ker≤W := by
  by_cases h : W=⊤
  · obtain ⟨f,c,ne,_⟩ := (enclosed_iff (∅:Finset (Cube (n+2)))).mp
      (small_enclosed _ (by simp))
    exact ⟨f,ne,h ▸ le_top⟩
  obtain ⟨f,ne,sub⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  have r := f.finrank_range_add_finrank_ker
  have whole : finrank Bit (Cube (n+2))=n+2 := finrank_fin_fun ..
  rw [LinearMap.range_eq_top.mpr (form_onto ne),finrank_top,finrank_self,whole] at r
  exact ⟨f,ne,(Submodule.eq_of_le_of_finrank_le sub (by omega)).symm.le⟩

theorem largest_dimension_event {n : ℕ} (A : Finset (Cube (n+2))) :
    contains_plane A ↔ n+1≤ maxCosetDim Bit (Cube (n+2)) ((A+A : Finset _) : Set _) := by
  let G := Cube (n+2)
  let dims : Set ℕ := {finrank Bit S.direction | (S : AffineSubspace Bit G) (_h : (S:Set G)⊆(A+A:Finset _))}
  have bd : BddAbove dims := ⟨n+2,fun z ⟨S,_,eq⟩ => eq ▸ (Submodule.finrank_le S.direction).trans_eq (finrank_fin_fun ..)⟩
  change _ ↔ n+1≤ sSup dims
  constructor
  · intro h
    obtain ⟨S,_,rank,sub⟩ := enclosed_gives_affine ((contains_plane_iff A).mp h)
    have take : finrank Bit S.direction∈dims := ⟨S,fun _ hx => sub _ hx,rfl⟩
    exact (show n+1≤finrank Bit S.direction by omega).trans (le_csSup bd take)
  · intro h
    obtain ⟨S,sub,size⟩ := Nat.sSup_mem (show dims.Nonempty from ⟨0,⊥,by simp,by simp⟩) bd
    have non : (S : Set G).Nonempty := by
      by_contra empty
      have bot : S=⊥ := by ext x; simp only [AffineSubspace.notMem_bot,iff_false]; exact fun hx => empty ⟨x,hx⟩
      rw [bot,AffineSubspace.direction_bot,finrank_bot] at size
      omega
    obtain ⟨y,hy⟩ := non
    have din : n+2≤finrank Bit S.direction+1 := by rw [size]; omega
    obtain ⟨f,hn,ker⟩ := direction_kernel S.direction din
    refine ⟨f,f y,hn,fun x hx => sub ?_⟩
    apply (AffineSubspace.vsub_right_mem_direction_iff_mem hy _).mp
    apply ker
    change f (x-y)=0
    rw [map_sub,hx,sub_self]

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.direction_kernel
#print axioms Green51OmissionHyperplaneWindow.largest_dimension_event
