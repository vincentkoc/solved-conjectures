import Green51AnchoredRankCriterion
import Green51MissingPlaneRecognition

/-! # Hyperplane containment for at most the dimension many points -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51OmissionHyperplaneWindow Module
open scoped Classical Pointwise

theorem enclosed_of_card_le {d : ℕ} (pos : 0< d) (D : Finset (Cube d))
    (size : D.card≤ d) : enclosed D := by
  rcases D.eq_empty_or_nonempty with rfl|non
  · exact small_enclosed _ (by simpa using pos)
  obtain ⟨x,hx⟩ := non
  let B := (D.erase x).image (fun y => y-x)
  have fewer : B.card< d := by
    have h := card_image_le (f:=fun y : Cube d => y-x) (s:=D.erase x)
    dsimp [B]
    have := card_erase_add_one hx
    omega
  let W := Submodule.span Bit (B:Set (Cube d))
  have proper : W≠⊤ := by
    intro eq
    have h : finrank Bit W≤ B.card := finrank_span_finset_le_card (R:=Bit) B
    rw [eq,finrank_top,show finrank Bit (Cube d)=d from finrank_fin_fun ..] at h
    omega
  obtain ⟨f,ne,sub⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
  apply (enclosed_iff D).mpr
  refine ⟨f,f x,ne,?_⟩
  intro y hy
  by_cases e : y=x
  · rw [e]
  have h : (y-x)∈B := mem_image_of_mem _ (mem_erase.mpr ⟨e,hy⟩)
  have eq : f (y-x)=0 := sub (Submodule.subset_span h)
  rwa [map_sub,sub_eq_zero] at eq

theorem all_small_omissions {n : ℕ} (A : Finset (Cube (n+2)))
    (few : ((univ.erase 0)∩(A+A)ᶜ).card≤ n+2) : contains_plane A := by
  apply (contains_plane_iff A).mpr
  exact enclosed_of_card_le (by omega) _ few

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.enclosed_of_card_le
#print axioms Green51ConditionalPlaneRanks.all_small_omissions
